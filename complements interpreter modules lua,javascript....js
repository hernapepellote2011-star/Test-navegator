local JS = {}

local JS_OP_LIMIT   = 120000
local JS_MAX_SCRIPT = 180000
local JS_MAX_SCRIPTS = 40

local UNDEF = { __js = "undefined" }
local NULL  = nil

local function isIdentStart(c) return c:match("[%a_$]") \~= nil end
local function isIdent(c)      return c:match("[%w_$]") \~= nil end

local KEYWORDS = {
	["var"]=true,["let"]=true,["const"]=true,["function"]=true,["return"]=true,
	["if"]=true,["else"]=true,["while"]=true,["for"]=true,["do"]=true,
	["break"]=true,["continue"]=true,["true"]=true,["false"]=true,["null"]=true,
	["undefined"]=true,["typeof"]=true,["new"]=true,["this"]=true,
	["try"]=true,["catch"]=true,["finally"]=true,["throw"]=true,
	["switch"]=true,["case"]=true,["default"]=true,["in"]=true,["of"]=true,
	["instanceof"]=true,["void"]=true,["delete"]=true,["with"]=true,
	["class"]=true,["extends"]=true,["super"]=true,["static"]=true,
	["import"]=true,["export"]=true,["from"]=true,["as"]=true,
	["async"]=true,["await"]=true,["yield"]=true,
}

function JS.tokenize(src)
	local tokens, i, n = {}, 1, #src
	local function peek(k) return src:sub(i+(k or 0), i+(k or 0)) end
	local function adv(k) i = i + (k or 1) end

	while i <= n do
		local c = peek()
		if c:match("%s") then
			adv()
		elseif c == "/" and peek(1) == "/" then
			adv(2)
			while i <= n and peek() \~= "\n" do adv() end
		elseif c == "/" and peek(1) == "*" then
			adv(2)
			while i <= n and not (peek() == "*" and peek(1) == "/") do adv() end
			adv(2)
		elseif c == '"' or c == "'" or c == "`" then
			local q, j, buf = c, i + 1, {}
			while j <= n do
				local ch = src:sub(j, j)
				if ch == "\\" then
					local nx = src:sub(j+1, j+1)
					local map = {n="\n",t="\t",r="\r",["\\"]="\\",["'"]="'",['"']='"',["`"]="`",["0"]="\0",["/"]="/"}
					if nx == "u" then
						local hex = src:sub(j+2, j+5)
						local code = tonumber(hex, 16)
						if code then
							buf[#buf+1] = (code < 128 and string.char(code)) or "?"
							j = j + 6
						else
							buf[#buf+1] = nx
							j = j + 2
						end
					elseif nx == "x" then
						local hex = src:sub(j+2, j+3)
						local code = tonumber(hex, 16)
						if code then
							buf[#buf+1] = string.char(code)
							j = j + 4
						else
							buf[#buf+1] = nx
							j = j + 2
						end
					else
						buf[#buf+1] = map[nx] or nx
						j = j + 2
					end
				elseif ch == q then
					j = j + 1
					break
				else
					buf[#buf+1] = ch
					j = j + 1
				end
			end
			tokens[#tokens+1] = {t="string", v=table.concat(buf)}
			i = j
		elseif c:match("%d") or (c == "." and peek(1):match("%d")) then
			local j = i
			while src:sub(j,j):match("[%d%.]") do j = j + 1 end
			if src:sub(j,j):match("[eE]") then
				j = j + 1
				if src:sub(j,j):match("[+-]") then j = j + 1 end
				while src:sub(j,j):match("%d") do j = j + 1 end
			end
			tokens[#tokens+1] = {t="number", v=tonumber(src:sub(i, j-1)) or 0}
			i = j
		elseif isIdentStart(c) then
			local j = i + 1
			while j <= n and isIdent(src:sub(j,j)) do j = j + 1 end
			local w = src:sub(i, j-1)
			if w == "true" or w == "false" then
				tokens[#tokens+1] = {t="bool", v=(w=="true")}
			elseif w == "null" then
				tokens[#tokens+1] = {t="null", v=nil}
			elseif w == "undefined" then
				tokens[#tokens+1] = {t="undefined", v=nil}
			elseif KEYWORDS[w] then
				tokens[#tokens+1] = {t=w, v=w}
			else
				tokens[#tokens+1] = {t="ident", v=w}
			end
			i = j
		else
			local two = src:sub(i, i+1)
			local three = src:sub(i, i+2)
			if three == "===" or three == "!==" or three == ">>>" or three == "..." then
				tokens[#tokens+1] = {t="op", v=three}
				i = i + 3
			elseif two == "==" or two == "!=" or two == "<=" or two == ">=" or two == "&&" or two == "||"
				or two == "++" or two == "--" or two == "+=" or two == "-=" or two == "*=" or two == "/="
				or two == "%=" or two == "<<" or two == ">>" or two == "=>" or two == "**" then
				tokens[#tokens+1] = {t="op", v=two}
				i = i + 2
			else
				tokens[#tokens+1] = {t="op", v=c}
				i = i + 1
			end
		end
	end
	tokens[#tokens+1] = {t="eof", v=""}
	return tokens
end

function JS.parse(tokens)
	local p = 1
	local function cur() return tokens[p] or {t="eof"} end
	local function at(t, v)
		local c = cur()
		return c.t == t and (v == nil or c.v == v)
	end
	local function atOp(v) return at("op", v) end
	local function eat(t, v)
		local c = cur()
		if c.t \~= t or (v \~= nil and c.v \~= v) then
			error("JS parse: expected "..tostring(t)..(v and (" "..v) or "").." got "..tostring(c.t).." "..tostring(c.v), 0)
		end
		p = p + 1
		return c
	end
	local function tryEat(t, v)
		if at(t, v) then p = p + 1 return true end
		return false
	end
	local function tryOp(v)
		if atOp(v) then p = p + 1 return true end
		return false
	end

	local parseExpr, parseStmt, parseBlock, parsePrimary, parseAssign

	parsePrimary = function()
		local c = cur()
		if c.t == "number" or c.t == "string" or c.t == "bool" then
			p = p + 1
			return {k="lit", v=c.v}
		end
		if c.t == "null" then p = p + 1 return {k="lit", v=nil} end
		if c.t == "undefined" then p = p + 1 return {k="undef"} end
		if c.t == "this" then p = p + 1 return {k="this"} end
		if c.t == "ident" then
			p = p + 1
			return {k="id", name=c.v}
		end
		if tryOp("(") then
			local e = parseExpr()
			eat("op", ")")
			return e
		end
		if atOp("[") then
			p = p + 1
			local els = {}
			while not atOp("]") and not at("eof") do
				if atOp(",") then
					els[#els+1] = {k="undef"}
					p = p + 1
				else
					els[#els+1] = parseAssign()
					if not tryOp(",") then break end
				end
			end
			eat("op", "]")
			return {k="arr", els=els}
		end
		if atOp("{") then
			p = p + 1
			local props = {}
			while not atOp("}") and not at("eof") do
				local key
				if at("ident") or at("string") or at("number") then
					key = cur().v
					p = p + 1
				else break end
				if not tryOp(":") then break end
				props[#props+1] = {key=tostring(key), val=parseAssign()}
				if not tryOp(",") then break end
			end
			eat("op", "}")
			return {k="obj", props=props}
		end
		if at("function") then
			p = p + 1
			local name = nil
			if at("ident") then name = cur().v ; p = p + 1 end
			eat("op", "(")
			local params = {}
			while not atOp(")") and not at("eof") do
				if at("ident") then params[#params+1] = cur().v ; p = p + 1 end
				if not tryOp(",") then break end
			end
			eat("op", ")")
			local body = parseBlock()
			return {k="fn", name=name, params=params, body=body}
		end
		error("JS parse: unexpected token "..tostring(c.t).." "..tostring(c.v), 0)
	end

	local function parseMember()
		local e = parsePrimary()
		while true do
			if tryOp(".") then
				local name = eat("ident").v
				e = {k="member", obj=e, prop=name}
			elseif tryOp("[") then
				local idx = parseExpr()
				eat("op", "]")
				e = {k="index", obj=e, idx=idx}
			elseif tryOp("(") then
				local args = {}
				if not atOp(")") then
					repeat
						args[#args+1] = parseAssign()
					until not tryOp(",")
				end
				eat("op", ")")
				e = {k="call", callee=e, args=args}
			else
				break
			end
		end
		return e
	end

	local function parseUnary()
		if tryOp("!") or tryOp("-") or tryOp("+") or tryOp("\~") then
			local op = tokens[p-1].v
			return {k="unary", op=op, arg=parseUnary()}
		end
		if at("typeof") then
			p = p + 1
			return {k="unary", op="typeof", arg=parseUnary()}
		end
		if at("void") then
			p = p + 1
			return {k="unary", op="void", arg=parseUnary()}
		end
		if at("new") then
			p = p + 1
			local callee = parseMember()
			return {k="new", callee=callee}
		end
		if tryOp("++") or tryOp("--") then
			local op = tokens[p-1].v
			return {k="pre", op=op, arg=parseUnary()}
		end
		local e = parseMember()
		if tryOp("++") or tryOp("--") then
			local op = tokens[p-1].v
			return {k="post", op=op, arg=e}
		end
		return e
	end

	local function parseBinary(precs, nextFn)
		return function()
			local left = nextFn()
			while true do
				local c = cur()
				if c.t \~= "op" or not precs[c.v] then break end
				local op = c.v
				p = p + 1
				local right = nextFn()
				left = {k="bin", op=op, left=left, right=right}
			end
			return left
		end
	end

	local parseMul   = parseBinary({["*"]=true,["/"]=true,["%"]=true,["**"]=true}, parseUnary)
	local parseAdd   = parseBinary({["+"]=true,["-"]=true}, parseMul)
	local parseShift = parseBinary({["<<"]=true,[">>"]=true,[">>>"]=true}, parseAdd)
	local parseCmp   = parseBinary({["<"]=true,[">"]=true,["<="]=true,[">="]=true,["in"]=true,["instanceof"]=true}, parseShift)
	local parseEq    = parseBinary({["=="]=true,["!="]=true,["==="]=true,["!=="]=true}, parseCmp)

	local function parseAnd()
		local left = parseEq()
		while tryOp("&&") do
			left = {k="and", left=left, right=parseEq()}
		end
		return left
	end
	local function parseOr()
		local left = parseAnd()
		while tryOp("||") do
			left = {k="or", left=left, right=parseAnd()}
		end
		return left
	end
	local function parseCond()
		local c = parseOr()
		if tryOp("?") then
			local a = parseAssign()
			eat("op", ":")
			local b = parseAssign()
			return {k="cond", c=c, a=a, b=b}
		end
		return c
	end

	parseAssign = function()
		local left = parseCond()
		local c = cur()
		if c.t == "op" and (c.v == "=" or c.v == "+=" or c.v == "-=" or c.v == "*=" or c.v == "/=" or c.v == "%=") then
			local op = c.v
			p = p + 1
			local right = parseAssign()
			return {k="assign", op=op, left=left, right=right}
		end
		if tryOp("=>") then
			local params = {}
			if left.k == "id" then params = {left.name} end
			local body = parseAssign()
			return {k="fn", name=nil, params=params, body={k="block", body={{k="return", expr=body}}}, arrow=true}
		end
		return left
	end

	parseExpr = function()
		local e = parseAssign()
		while tryOp(",") do
			e = {k="seq", left=e, right=parseAssign()}
		end
		return e
	end

	parseBlock = function()
		eat("op", "{")
		local body = {}
		while not atOp("}") and not at("eof") do
			body[#body+1] = parseStmt()
		end
		eat("op", "}")
		return {k="block", body=body}
	end

	parseStmt = function()
		if atOp(";") then p = p + 1 return {k="empty"} end
		if atOp("{") then return parseBlock() end
		if at("var") or at("let") or at("const") then
			p = p + 1
			local decls = {}
			repeat
				local name = eat("ident").v
				local init = nil
				if tryOp("=") then init = parseAssign() end
				decls[#decls+1] = {name=name, init=init}
			until not tryOp(",")
			tryOp(";")
			return {k="var", decls=decls}
		end
		if at("function") then
			p = p + 1
			local name = eat("ident").v
			eat("op", "(")
			local params = {}
			while not atOp(")") and not at("eof") do
				if at("ident") then params[#params+1] = cur().v ; p = p + 1 end
				if not tryOp(",") then break end
			end
			eat("op", ")")
			local body = parseBlock()
			return {k="fndecl", name=name, params=params, body=body}
		end
		if at("if") then
			p = p + 1
			eat("op", "(")
			local cond = parseExpr()
			eat("op", ")")
			local thenS = parseStmt()
			local elseS = nil
			if at("else") then p = p + 1 elseS = parseStmt() end
			return {k="if", cond=cond, thenS=thenS, elseS=elseS}
		end
		if at("while") then
			p = p + 1
			eat("op", "(")
			local cond = parseExpr()
			eat("op", ")")
			return {k="while", cond=cond, body=parseStmt()}
		end
		if at("do") then
			p = p + 1
			local body = parseStmt()
			eat("while")
			eat("op", "(")
			local cond = parseExpr()
			eat("op", ")")
			tryOp(";")
			return {k="dowhile", cond=cond, body=body}
		end
		if at("for") then
			p = p + 1
			eat("op", "(")
			local init, cond, step
			if at("var") or at("let") or at("const") then
				init = parseStmt()
			elseif atOp(";") then
				p = p + 1
				init = {k="empty"}
			else
				init = {k="expr", expr=parseExpr()}
				eat("op", ";")
			end
			if not atOp(";") then cond = parseExpr() end
			eat("op", ";")
			if not atOp(")") then step = parseExpr() end
			eat("op", ")")
			return {k="for", init=init, cond=cond, step=step, body=parseStmt()}
		end
		if at("return") then
			p = p + 1
			local expr = nil
			if not atOp(";") and not atOp("}") then expr = parseExpr() end
			tryOp(";")
			return {k="return", expr=expr}
		end
		if at("break") then p = p + 1 tryOp(";") return {k="break"} end
		if at("continue") then p = p + 1 tryOp(";") return {k="continue"} end
		if at("throw") then
			p = p + 1
			local expr = parseExpr()
			tryOp(";")
			return {k="throw", expr=expr}
		end
		if at("try") then
			p = p + 1
			local body = parseBlock()
			local catchName, catchBody, finallyBody
			if at("catch") then
				p = p + 1
				if tryOp("(") then
					if at("ident") then catchName = cur().v ; p = p + 1 end
					eat("op", ")")
				end
				catchBody = parseBlock()
			end
			if at("finally") then
				p = p + 1
				finallyBody = parseBlock()
			end
			return {k="try", body=body, catchName=catchName, catchBody=catchBody, finallyBody=finallyBody}
		end
		local e = parseExpr()
		tryOp(";")
		return {k="expr", expr=e}
	end

	local body = {}
	while not at("eof") do
		body[#body+1] = parseStmt()
	end
	return {k="program", body=body}
end

local function jsType(v)
	if v == UNDEF then return "undefined" end
	if v == nil then return "object" end
	local t = type(v)
	if t == "table" then
		if v.__js == "undefined" then return "undefined" end
		if v.__fn then return "function" end
		if v.__dom then return "object" end
		return "object"
	end
	if t == "number" then return "number" end
	if t == "string" then return "string" end
	if t == "boolean" then return "boolean" end
	if t == "function" then return "function" end
	return "object"
end

local function jsTruthy(v)
	if v == nil or v == UNDEF or v == false or v == 0 or v == "" then return false end
	return true
end

local function jsToNumber(v)
	if type(v) == "number" then return v end
	if v == nil or v == UNDEF then return 0/0 end
	if type(v) == "boolean" then return v and 1 or 0 end
	if type(v) == "string" then return tonumber(v) or 0/0 end
	return 0/0
end

local function jsToString(v)
	if v == nil then return "null" end
	if v == UNDEF then return "undefined" end
	if type(v) == "table" then
		if v.__fn then return "[Function]" end
		if v.__dom then return "[object HTMLElement]" end
		return "[object Object]"
	end
	return tostring(v)
end

local function jsNewEnv(parent)
	return {__parent = parent, __vars = {}, __defined = {}}
end

local function jsEnvGet(env, name)
	local e = env
	while e do
		if e.__defined and e.__defined[name] then return e.__vars[name] end
		if rawget(e.__vars, name) \~= nil then return e.__vars[name] end
		e = e.__parent
	end
	return UNDEF
end

local function jsEnvHas(env, name)
	local e = env
	while e do
		if e.__defined and e.__defined[name] then return true, e end
		if rawget(e.__vars, name) \~= nil then return true, e end
		e = e.__parent
	end
	return false, nil
end

local function jsEnvSet(env, name, val)
	local has, e = jsEnvHas(env, name)
	if has and e then
		e.__vars[name] = val
		return
	end
	env.__vars[name] = val
	env.__defined = env.__defined or {}
	env.__defined[name] = true
end

local function jsEnvDecl(env, name, val)
	env.__vars[name] = val
	env.__defined = env.__defined or {}
	env.__defined[name] = true
end

local function jsMakeFn(params, body, closureEnv, name)
	return {
		__fn = true,
		params = params,
		body = body,
		env = closureEnv,
		name = name,
	}
end

local function jsGetProp(obj, key)
	if obj == nil or obj == UNDEF then return UNDEF end
	key = tostring(key)
	if type(obj) == "string" then
		if key == "length" then return #obj end
		local idx = tonumber(key)
		if idx and idx >= 0 and idx < #obj then return obj:sub(idx+1, idx+1) end
		return UNDEF
	end
	if type(obj) \~= "table" then return UNDEF end
	if obj.__dom and obj.props and obj.props[key] \~= nil then return obj.props[key] end
	local v = obj[key]
	if v == nil then return UNDEF end
	return v
end

local function jsSetProp(obj, key, val, ctx)
	if obj == nil or obj == UNDEF or type(obj) \~= "table" then return end
	key = tostring(key)
	if obj.__dom then
		obj.props = obj.props or {}
		obj.props[key] = val
		if key == "innerHTML" or key == "textContent" or key == "innerText" then
			obj._dirty = true
		end
		return
	end
	obj[key] = val
	if ctx and key == "href" and obj == ctx.location and type(val) == "string" and val \~= "" then
		ctx.redirect = val
	end
end

local jsEval, jsExec

jsEval = function(node, env, ctx)
	ctx = ctx or {ops=0, this=nil, write="", redirect=nil, logs={}}
	ctx.ops = (ctx.ops or 0) + 1
	if ctx.ops > JS_OP_LIMIT then error("JS: límite de operaciones", 0) end
	if not node then return UNDEF end
	local k = node.k

	if k == "lit" then return node.v end
	if k == "undef" then return UNDEF end
	if k == "this" then return ctx.this end
	if k == "id" then return jsEnvGet(env, node.name) end
	if k == "arr" then
		local a = {}
		for i, el in ipairs(node.els) do a[i] = jsEval(el, env, ctx) end
		a.length = #a
		return a
	end
	if k == "obj" then
		local o = {}
		for _, pr in ipairs(node.props) do
			o[pr.key] = jsEval(pr.val, env, ctx)
		end
		return o
	end
	if k == "fn" then
		return jsMakeFn(node.params, node.body, env, node.name)
	end
	if k == "member" or k == "index" then
		local obj = jsEval(node.obj, env, ctx)
		local prop = (k == "member") and node.prop or jsEval(node.idx, env, ctx)
		return jsGetProp(obj, prop)
	end
	if k == "call" then
		local callee, thisObj
		if node.callee.k == "member" or node.callee.k == "index" then
			thisObj = jsEval(node.callee.obj, env, ctx)
			local prop = (node.callee.k == "member") and node.callee.prop or jsEval(node.callee.idx, env, ctx)
			callee = jsGetProp(thisObj, prop)
		else
			callee = jsEval(node.callee, env, ctx)
			thisObj = ctx.globalThis
		end
		local args = {}
		for i, a in ipairs(node.args) do args[i] = jsEval(a, env, ctx) end
		if type(callee) == "function" then
			return callee(thisObj, args, ctx)
		end
		if type(callee) == "table" and callee.__fn then
			local child = jsNewEnv(callee.env)
			for i, pname in ipairs(callee.params) do
				jsEnvDecl(child, pname, args[i] \~= nil and args[i] or UNDEF)
			end
			jsEnvDecl(child, "arguments", args)
			local prev = ctx.this
			ctx.this = thisObj
			local ok, res = pcall(function()
				return jsExec(callee.body, child, ctx)
			end)
			ctx.this = prev
			if not ok then
				if type(res) == "table" and res.__ret then return res.v end
				error(res, 0)
			end
			if type(res) == "table" and res.__ret then return res.v end
			return UNDEF
		end
		return UNDEF
	end
	if k == "new" then
		local obj = {}
		local callee = node.callee
		if callee.k == "call" then
			local ctor = jsEval(callee.callee, env, ctx)
			local args = {}
			for i, a in ipairs(callee.args) do args[i] = jsEval(a, env, ctx) end
			if type(ctor) == "function" then
				return ctor(obj, args, ctx) or obj
			end
			if type(ctor) == "table" and ctor.__fn then
				local child = jsNewEnv(ctor.env)
				for i, pname in ipairs(ctor.params) do
					jsEnvDecl(child, pname, args[i] or UNDEF)
				end
				local prev = ctx.this
				ctx.this = obj
				pcall(function() jsExec(ctor.body, child, ctx) end)
				ctx.this = prev
				return obj
			end
		else
			local ctor = jsEval(callee, env, ctx)
			if type(ctor) == "table" and ctor.__fn then
				local child = jsNewEnv(ctor.env)
				local prev = ctx.this
				ctx.this = obj
				pcall(function() jsExec(ctor.body, child, ctx) end)
				ctx.this = prev
			end
		end
		return obj
	end
	if k == "unary" then
		local a = jsEval(node.arg, env, ctx)
		if node.op == "!" then return not jsTruthy(a) end
		if node.op == "-" then return -jsToNumber(a) end
		if node.op == "+" then return jsToNumber(a) end
		if node.op == "\~" then return bit32 and bit32.bnot(jsToNumber(a)) or 0 end
		if node.op == "typeof" then return jsType(a) end
		if node.op == "void" then return UNDEF end
		return UNDEF
	end
	if k == "bin" then
		local op = node.op
		local l = jsEval(node.left, env, ctx)
		local r = jsEval(node.right, env, ctx)
		if op == "+" then
			if type(l) == "string" or type(r) == "string" then
				return jsToString(l) .. jsToString(r)
			end
			return jsToNumber(l) + jsToNumber(r)
		end
		if op == "-" then return jsToNumber(l) - jsToNumber(r) end
		if op == "*" then return jsToNumber(l) * jsToNumber(r) end
		if op == "/" then return jsToNumber(l) / jsToNumber(r) end
		if op == "%" then return jsToNumber(l) % jsToNumber(r) end
		if op == "**" then return jsToNumber(l) ^ jsToNumber(r) end
		if op == "<" then return jsToNumber(l) < jsToNumber(r) end
		if op == ">" then return jsToNumber(l) > jsToNumber(r) end
		if op == "<=" then return jsToNumber(l) <= jsToNumber(r) end
		if op == ">=" then return jsToNumber(l) >= jsToNumber(r) end
		if op == "==" or op == "===" then return l == r end
		if op == "!=" or op == "!==" then return l \~= r end
		return UNDEF
	end
	if k == "and" then
		local l = jsEval(node.left, env, ctx)
		if not jsTruthy(l) then return l end
		return jsEval(node.right, env, ctx)
	end
	if k == "or" then
		local l = jsEval(node.left, env, ctx)
		if jsTruthy(l) then return l end
		return jsEval(node.right, env, ctx)
	end
	if k == "cond" then
		if jsTruthy(jsEval(node.c, env, ctx)) then return jsEval(node.a, env, ctx) end
		return jsEval(node.b, env, ctx)
	end
	if k == "seq" then
		jsEval(node.left, env, ctx)
		return jsEval(node.right, env, ctx)
	end
	if k == "assign" then
		local right = jsEval(node.right, env, ctx)
		local left = node.left
		local val = right
		if node.op \~= "=" then
			local cur
			if left.k == "id" then cur = jsEnvGet(env, left.name)
			elseif left.k == "member" then cur = jsGetProp(jsEval(left.obj, env, ctx), left.prop)
			elseif left.k == "index" then cur = jsGetProp(jsEval(left.obj, env, ctx), jsEval(left.idx, env, ctx))
			else cur = UNDEF end
			if node.op == "+=" then
				if type(cur) == "string" or type(right) == "string" then val = jsToString(cur)..jsToString(right)
				else val = jsToNumber(cur)+jsToNumber(right) end
			elseif node.op == "-=" then val = jsToNumber(cur)-jsToNumber(right)
			elseif node.op == "*=" then val = jsToNumber(cur)*jsToNumber(right)
			elseif node.op == "/=" then val = jsToNumber(cur)/jsToNumber(right)
			elseif node.op == "%=" then val = jsToNumber(cur)%jsToNumber(right)
			end
		end
		if left.k == "id" then jsEnvSet(env, left.name, val)
		elseif left.k == "member" then jsSetProp(jsEval(left.obj, env, ctx), left.prop, val, ctx)
		elseif left.k == "index" then jsSetProp(jsEval(left.obj, env, ctx), jsEval(left.idx, env, ctx), val, ctx)
		end
		return val
	end
	if k == "pre" or k == "post" then
		local left = node.arg
		local cur
		if left.k == "id" then cur = jsEnvGet(env, left.name)
		elseif left.k == "member" then cur = jsGetProp(jsEval(left.obj, env, ctx), left.prop)
		else cur = 0 end
		local n = jsToNumber(cur)
		local nv = (node.op == "++") and (n+1) or (n-1)
		if left.k == "id" then jsEnvSet(env, left.name, nv)
		elseif left.k == "member" then jsSetProp(jsEval(left.obj, env, ctx), left.prop, nv, ctx)
		end
		return (k == "pre") and nv or n
	end
	return UNDEF
end

jsExec = function(node, env, ctx)
	ctx = ctx or {ops=0}
	ctx.ops = (ctx.ops or 0) + 1
	if ctx.ops > JS_OP_LIMIT then error("JS: límite de operaciones", 0) end
	if not node then return UNDEF end
	local k = node.k
	if k == "program" or k == "block" then
		local child = (k == "block") and jsNewEnv(env) or env
		if k == "block" then
			for _, st in ipairs(node.body) do
				if st.k == "fndecl" then
					jsEnvDecl(child, st.name, jsMakeFn(st.params, st.body, child, st.name))
				end
			end
		end
		local last = UNDEF
		for _, st in ipairs(node.body) do
			last = jsExec(st, child, ctx)
			if type(last) == "table" and (last.__ret or last.__break or last.__continue) then return last end
		end
		return last
	end
	if k == "empty" then return UNDEF end
	if k == "expr" then return jsEval(node.expr, env, ctx) end
	if k == "var" then
		for _, d in ipairs(node.decls) do
			local v = d.init and jsEval(d.init, env, ctx) or UNDEF
			jsEnvDecl(env, d.name, v)
		end
		return UNDEF
	end
	if k == "fndecl" then
		jsEnvDecl(env, node.name, jsMakeFn(node.params, node.body, env, node.name))
		return UNDEF
	end
	if k == "if" then
		if jsTruthy(jsEval(node.cond, env, ctx)) then return jsExec(node.thenS, env, ctx) end
		if node.elseS then return jsExec(node.elseS, env, ctx) end
		return UNDEF
	end
	if k == "while" then
		local guard = 0
		while jsTruthy(jsEval(node.cond, env, ctx)) do
			guard = guard + 1
			if guard > 15000 then error("JS: bucle infinito", 0) end
			local r = jsExec(node.body, env, ctx)
			if type(r) == "table" then
				if r.__ret then return r end
				if r.__break then break end
			end
		end
		return UNDEF
	end
	if k == "dowhile" then
		local guard = 0
		repeat
			guard = guard + 1
			if guard > 15000 then error("JS: bucle infinito", 0) end
			local r = jsExec(node.body, env, ctx)
			if type(r) == "table" then
				if r.__ret then return r end
				if r.__break then break end
			end
		until not jsTruthy(jsEval(node.cond, env, ctx))
		return UNDEF
	end
	if k == "for" then
		if node.init then jsExec(node.init, env, ctx) end
		local guard = 0
		while true do
			if node.cond and not jsTruthy(jsEval(node.cond, env, ctx)) then break end
			guard = guard + 1
			if guard > 15000 then error("JS: bucle infinito", 0) end
			local r = jsExec(node.body, env, ctx)
			if type(r) == "table" then
				if r.__ret then return r end
				if r.__break then break end
			end
			if node.step then jsEval(node.step, env, ctx) end
		end
		return UNDEF
	end
	if k == "return" then
		local v = node.expr and jsEval(node.expr, env, ctx) or UNDEF
		return {__ret=true, v=v}
	end
	if k == "break" then return {__break=true} end
	if k == "continue" then return {__continue=true} end
	if k == "throw" then
		error(jsToString(jsEval(node.expr, env, ctx)), 0)
	end
	if k == "try" then
		local ok, res = pcall(function() return jsExec(node.body, env, ctx) end)
		if not ok then
			if node.catchBody then
				local child = jsNewEnv(env)
				if node.catchName then jsEnvDecl(child, node.catchName, tostring(res)) end
				res = jsExec(node.catchBody, child, ctx)
			else
				error(res, 0)
			end
		end
		if node.finallyBody then jsExec(node.finallyBody, env, ctx) end
		return res
	end
	return UNDEF
end

local function jsNative(fn)
	return function(thisObj, args, ctx)
		return fn(thisObj, args or {}, ctx)
	end
end

function JS.buildStdlib(ctx, baseUrl)
	local global = {}
	local env = jsNewEnv(nil)
	env.__vars = global
	env.__defined = {}

	local function def(name, val)
		global[name] = val
		env.__defined[name] = true
	end

	def("undefined", UNDEF)
	def("NaN", 0/0)
	def("Infinity", math.huge)
	def("parseInt", jsNative(function(_, args)
		return tonumber(tostring(args[1] or ""):match("^%-?%d+")) or 0/0
	end))
	def("parseFloat", jsNative(function(_, args)
		return tonumber(tostring(args[1] or "")) or 0/0
	end))
	def("isNaN", jsNative(function(_, args)
		local n = jsToNumber(args[1])
		return n \~= n
	end))
	def("String", jsNative(function(_, args) return jsToString(args[1]) end))
	def("Number", jsNative(function(_, args) return jsToNumber(args[1]) end))
	def("Boolean", jsNative(function(_, args) return jsTruthy(args[1]) end))
	def("Array", jsNative(function(_, args)
		local a = {}
		for i, v in ipairs(args) do a[i] = v end
		a.length = #a
		return a
	end))
	def("Object", jsNative(function() return {} end))

	local Math = {
		floor  = jsNative(function(_, a) return math.floor(jsToNumber(a[1])) end),
		ceil   = jsNative(function(_, a) return math.ceil(jsToNumber(a[1])) end),
		round  = jsNative(function(_, a) return math.floor(jsToNumber(a[1])+0.5) end),
		abs    = jsNative(function(_, a) return math.abs(jsToNumber(a[1])) end),
		min    = jsNative(function(_, a)
			local m = math.huge
			for _, v in ipairs(a) do m = math.min(m, jsToNumber(v)) end
			return m
		end),
		max    = jsNative(function(_, a)
			local m = -math.huge
			for _, v in ipairs(a) do m = math.max(m, jsToNumber(v)) end
			return m
		end),
		sqrt   = jsNative(function(_, a) return math.sqrt(jsToNumber(a[1])) end),
		pow    = jsNative(function(_, a) return jsToNumber(a[1]) ^ jsToNumber(a[2]) end),
		random = jsNative(function() return math.random() end),
		PI     = math.pi,
	}
	def("Math", Math)

	def("JSON", {
		parse = jsNative(function(_, a)
			local ok, v = pcall(function()
				return game:GetService("HttpService"):JSONDecode(tostring(a[1] or ""))
			end)
			if ok then return v end
			error("JSON.parse error", 0)
		end),
		stringify = jsNative(function(_, a)
			local ok, v = pcall(function()
				return game:GetService("HttpService"):JSONEncode(a[1])
			end)
			return ok and v or "null"
		end),
	})

	def("console", {
		log = jsNative(function(_, a, c)
			local parts = {}
			for _, v in ipairs(a) do parts[#parts+1] = jsToString(v) end
			local line = table.concat(parts, " ")
			c.logs = c.logs or {}
			c.logs[#c.logs+1] = line
			return UNDEF
		end),
		warn  = jsNative(function(_, a, c) return global.console.log(nil, a, c) end),
		error = jsNative(function(_, a, c) return global.console.log(nil, a, c) end),
	})

	local location = {}
	location.href     = baseUrl or ""
	location.pathname = (baseUrl or ""):match("https?://[^/]+(/[^?]*)") or "/"
	location.search   = (baseUrl or ""):match("(%?.*)$") or ""
	location.hash     = ""
	location.assign   = jsNative(function(_, a, c)
		local u = tostring(a[1] or "")
		if u \~= "" then c.redirect = u end
		return UNDEF
	end)
	location.replace = location.assign
	def("location", location)

	local bodyEl = {__dom=true, tag="body", props={innerHTML=""}, children={}, id=""}
	local elementsById = {}
	local document = {__dom=true, tag="document", props={}, children={bodyEl}}
	document.body = bodyEl
	document.title = ""
	document.documentElement = document

	document.write = jsNative(function(_, a, c)
		local s = ""
		for _, v in ipairs(a) do s = s .. jsToString(v) end
		c.write = (c.write or "") .. s
		bodyEl.props.innerHTML = (bodyEl.props.innerHTML or "") .. s
		return UNDEF
	end)
	document.writeln = jsNative(function(_, a, c)
		a = a or {}
		a[#a+1] = "\n"
		return document.write(nil, a, c)
	end)
	document.getElementById = jsNative(function(_, a)
		local id = tostring(a[1] or "")
		return elementsById[id] or UNDEF
	end)
	document.createElement = jsNative(function(_, a)
		local tag = tostring(a[1] or "div"):lower()
		return {__dom=true, tag=tag, props={}, children={}}
	end)
	document.querySelector = jsNative(function(_, a)
		local sel = tostring(a[1] or "")
		local id = sel:match("^#([%w%-%_]+)$")
		if id then return elementsById[id] or UNDEF end
		return UNDEF
	end)
	document.querySelectorAll = jsNative(function() return {length=0} end)
	document.getElementsByTagName = jsNative(function() return {length=0} end)

	local function bindEl(el)
		el.setAttribute = jsNative(function(this, a, c)
			jsSetProp(this, tostring(a[1] or ""), a[2], c)
			if tostring(a[1] or "") == "id" then elementsById[tostring(a[2])] = this end
			return UNDEF
		end)
		el.getAttribute = jsNative(function(this, a)
			return jsGetProp(this, tostring(a[1] or ""))
		end)
		el.appendChild = jsNative(function(this, a)
			local ch = a[1]
			if type(ch) == "table" then
				this.children = this.children or {}
				this.children[#this.children+1] = ch
			end
			return ch
		end)
		el.removeChild = jsNative(function(this, a) return a[1] end)
		return el
	end
	bindEl(bodyEl)

	def("document", document)

	local window = global
	def("window", window)
	def("self", window)
	def("top", window)
	def("parent", window)
	def("globalThis", window)
	ctx.globalThis = window
	window.location = location
	window.document = document
	window.console = global.console
	window.innerWidth = 800
	window.innerHeight = 600
	window.navigator = {userAgent = "ClaudeBrowser/1.0"}
	window.encodeURIComponent = jsNative(function(_, a)
		return (tostring(a[1] or ""):gsub("[^%w%-_%.\~]", function(c)
			return string.format("%%%02X", c:byte())
		end))
	end)
	window.decodeURIComponent = jsNative(function(_, a)
		local s = tostring(a[1] or ""):gsub("+", " ")
		return (s:gsub("%%(%x%x)", function(h) return string.char(tonumber(h, 16)) end))
	end)
	window.setTimeout = jsNative(function(_, a, c)
		local fn, ms = a[1], jsToNumber(a[2] or 0)
		if ms <= 0 and type(fn) == "table" and fn.__fn then
			local child = jsNewEnv(fn.env)
			pcall(function() jsExec(fn.body, child, c) end)
		end
		return 0
	end)
	window.setInterval = window.setTimeout
	window.clearTimeout = jsNative(function() return UNDEF end)
	window.clearInterval = window.clearTimeout
	window.alert = jsNative(function(_, a, c)
		c.logs = c.logs or {}
		c.logs[#c.logs+1] = "[alert] "..jsToString(a[1])
		return UNDEF
	end)

	ctx.document = document
	ctx.location = location
	ctx.elementsById = elementsById
	ctx.baseUrl = baseUrl
	return env, global
end

function JS.run(code, baseUrl, opts)
	opts = opts or {}
	if type(code) \~= "string" or code == "" then
		return {ok=true, write="", redirect=nil, logs={}}
	end
	if #code > JS_MAX_SCRIPT then code = code:sub(1, JS_MAX_SCRIPT) end

	local ctx = {ops=0, write="", redirect=nil, logs={}, this=nil, baseUrl=baseUrl}
	local env = select(1, JS.buildStdlib(ctx, baseUrl))
	ctx.this = env.__vars

	if opts.documentTitle then
		env.__vars.document.title = opts.documentTitle
	end

	local ok, err = pcall(function()
		local tokens = JS.tokenize(code)
		local ast = JS.parse(tokens)
		jsExec(ast, env, ctx)
	end)

	return {
		ok       = ok,
		error    = ok and nil or tostring(err),
		write    = ctx.write or "",
		redirect = ctx.redirect,
		logs     = ctx.logs or {},
		ops      = ctx.ops,
	}
end

return JS
