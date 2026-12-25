local __RAPI, __H = ...
__H = __H or {}
local setmetatable, getmetatable, next, pairs, ipairs, rawget, rawset, rawequal, tostring, tonumber, select, unpack = setmetatable, getmetatable, next, pairs, ipairs, rawget, rawset, rawequal, tostring, tonumber, select, unpack
local string, table, math, coroutine, os, bit32, buffer, utf8, debug = string, table, math, coroutine, os, bit32, buffer, utf8, debug
local rawT = setmetatable({}, {__mode = "k"})
local rt, rtype, rprint, rpcall = typeof, type, print, pcall
local rerror0 = error
__H.errs = {}
local function rerror(m, l)
	if #__H.errs < 200 then __H.errs[#__H.errs + 1] = tostring(m) end
	rerror0(m, (l or 1) + 1)
end
local fmt, floor, ceil, sqrt, huge, abs = string.format, math.floor, math.ceil, math.sqrt, math.huge, math.abs
local G = getfenv and getfenv(0) or _G
local function setg(k, v) __H.env[k] = v end
__H.env = __H.env or {}
local env = __H.env
local function tag(o, t) rawT[o] = t return o end
env.typeof = function(...)
	if select("#", ...) == 0 then rerror("missing argument #1", 2) end
	local v = ...
	return (v ~= nil and rawT[v]) or rt(v)
end
env.type = function(...)
	if select("#", ...) == 0 then rerror("missing argument #1 to 'type'", 2) end
	local v = ...
	local t = v ~= nil and rawT[v]
	if t then return t == "Vector3" and "vector" or "userdata" end
	return rtype(v)
end
local typeof = env.typeof
local sbuf = buffer.create(4)
local function fr(x)
	buffer.writef32(sbuf, 0, x or 0)
	return buffer.readf32(sbuf, 0)
end
local function nm(v, i, fname)
	if v == nil then return 0 end
	if rtype(v) == "string" then local n = tonumber(v) if n then return n end end
	if rtype(v) ~= "number" then rerror(fmt("invalid argument #%d to '%s' (number expected, got %s)", i, fname or "new", typeof(v)), 3) end
	return v
end
local function gs(x) return fmt("%.6g", x) end
local data = setmetatable({}, {__mode = "k"})
local function vclass(name, idx, ops, tos)
	local mt = ops or {}
	mt.__index = function(s, k)
		local r = idx(data[s], k, s)
		if r == nil then rerror(tostring(k) .. " is not a valid member of " .. name, 2) end
		return r
	end
	mt.__newindex = function(s, k) rerror(tostring(k) .. " cannot be assigned to", 2) end
	mt.__tostring = tos or function() return name end
	mt.__metatable = "The metatable is locked"
	return function(d)
		local o = setmetatable({}, mt)
		data[o] = d
		return tag(o, name)
	end
end
local function chk(v, t, i, f)
	if typeof(v) ~= t then rerror(fmt("invalid argument #%d to '%s' (%s expected, got %s)", i, f or "?", t, v == nil and "nil" or typeof(v)), 3) end
	return data[v]
end
local V3, V2, CF, C3, UD, UD2
local function lerp(a, b, t) return a + (b - a) * t end
local function fuzzy(a, b, e) return abs(a - b) <= (e or 1e-5) * (abs(a) + 1) end
local v3m = {
	Cross = function(a, b) a, b = data[a], chk(b, "Vector3", 1, "Cross") return V3(a[2]*b[3]-a[3]*b[2], a[3]*b[1]-a[1]*b[3], a[1]*b[2]-a[2]*b[1]) end,
	Dot = function(a, b) a, b = data[a], chk(b, "Vector3", 1, "Dot") return fr(a[1]*b[1]+a[2]*b[2]+a[3]*b[3]) end,
	Lerp = function(a, b, t) a, b = data[a], chk(b, "Vector3", 1, "Lerp") return V3(lerp(a[1],b[1],t), lerp(a[2],b[2],t), lerp(a[3],b[3],t)) end,
	FuzzyEq = function(a, b, e) a, b = data[a], data[b] return fuzzy(a[1],b[1],e) and fuzzy(a[2],b[2],e) and fuzzy(a[3],b[3],e) end,
	Abs = function(a) a = data[a] return V3(abs(a[1]), abs(a[2]), abs(a[3])) end,
	Floor = function(a) a = data[a] return V3(floor(a[1]), floor(a[2]), floor(a[3])) end,
	Ceil = function(a) a = data[a] return V3(ceil(a[1]), ceil(a[2]), ceil(a[3])) end,
	Sign = function(a) a = data[a] return V3(math.sign(a[1]), math.sign(a[2]), math.sign(a[3])) end,
	Max = function(a, b) a, b = data[a], data[b] return V3(math.max(a[1],b[1]), math.max(a[2],b[2]), math.max(a[3],b[3])) end,
	Min = function(a, b) a, b = data[a], data[b] return V3(math.min(a[1],b[1]), math.min(a[2],b[2]), math.min(a[3],b[3])) end,
	Angle = function(a, b, ax)
		local c = V3(0,0,0)
		local x, y = data[a], data[b]
		local cx, cy, cz = x[2]*y[3]-x[3]*y[2], x[3]*y[1]-x[1]*y[3], x[1]*y[2]-x[2]*y[1]
		local r = math.atan2(sqrt(cx*cx+cy*cy+cz*cz), x[1]*y[1]+x[2]*y[2]+x[3]*y[3])
		if ax then local z = data[ax] if cx*z[1]+cy*z[2]+cz*z[3] < 0 then r = -r end end
		return fr(r)
	end,
}
local function mag3(d) return fr(sqrt(d[1]*d[1]+d[2]*d[2]+d[3]*d[3])) end
local function arith(n, mk, dim)
	local ops = {}
	local function two(a, b, f, sym)
		local x, y = rawT[a] == n and data[a], rawT[b] == n and data[b]
		if rtype(a) == "number" then x = {a, a, a} end
		if rtype(b) == "number" then y = {b, b, b} end
		if not x or not y then rerror(fmt("attempt to perform arithmetic (%s) on %s and %s", sym, typeof(a), typeof(b)), 3) end
		return mk()(f(x[1], y[1]), f(x[2], y[2]), dim > 2 and f(x[3], y[3]) or nil)
	end
	local function same(a, b, sym) if typeof(a) ~= typeof(b) then rerror(fmt("attempt to perform arithmetic (%s) on %s and %s", sym, typeof(a), typeof(b)), 3) end end
	ops.__add = function(a, b) same(a, b, "add") return two(a, b, function(x, y) return x + y end, "add") end
	ops.__sub = function(a, b) same(a, b, "sub") return two(a, b, function(x, y) return x - y end, "sub") end
	ops.__mul = function(a, b) return two(a, b, function(x, y) return x * y end, "mul") end
	ops.__div = function(a, b) return two(a, b, function(x, y) return x / y end, "div") end
	ops.__idiv = function(a, b) return two(a, b, function(x, y) return floor(x / y) end, "idiv") end
	ops.__unm = function(a) a = data[a] return mk()(-a[1], -a[2], dim > 2 and -a[3] or nil) end
	ops.__eq = function(a, b) a, b = data[a], data[b] return a[1] == b[1] and a[2] == b[2] and (dim < 3 or a[3] == b[3]) end
	return ops
end
local mv3 = vclass("Vector3", function(d, k)
	if k == "X" or k == "x" then return d[1] elseif k == "Y" or k == "y" then return d[2] elseif k == "Z" or k == "z" then return d[3]
	elseif k == "Magnitude" or k == "magnitude" then return mag3(d)
	elseif k == "Unit" or k == "unit" then local m = sqrt(d[1]*d[1]+d[2]*d[2]+d[3]*d[3]) return V3(d[1]/m, d[2]/m, d[3]/m) end
	return v3m[k] or (rtype(k) == "string" and v3m[string.upper(string.sub(k, 1, 1)) .. string.sub(k, 2)]) or nil
end, arith("Vector3", function() return V3 end, 3), function(s) local d = data[s] return gs(d[1]) .. ", " .. gs(d[2]) .. ", " .. gs(d[3]) end)
V3 = function(x, y, z) return mv3{fr(x), fr(y), fr(z)} end
local nid = {Right = {1,0,0}, Top = {0,1,0}, Back = {0,0,1}, Left = {-1,0,0}, Bottom = {0,-1,0}, Front = {0,0,-1}}
env.Vector3 = { new = function(x, y, z) return V3(nm(x, 1), nm(y, 2), nm(z, 3)) end,
	FromNormalId = function(n) local t = nid[n.Name] return V3(t[1], t[2], t[3]) end,
	fromNormalId = function(n) local t = nid[n.Name] return V3(t[1], t[2], t[3]) end,
	FromAxis = function(n) return V3(n.Name == "X" and 1 or 0, n.Name == "Y" and 1 or 0, n.Name == "Z" and 1 or 0) end,
	zero = V3(0,0,0), one = V3(1,1,1), xAxis = V3(1,0,0), yAxis = V3(0,1,0), zAxis = V3(0,0,1) }
local v2m = {
	Dot = function(a, b) a, b = data[a], chk(b, "Vector2", 1, "Dot") return fr(a[1]*b[1]+a[2]*b[2]) end,
	Cross = function(a, b) a, b = data[a], chk(b, "Vector2", 1, "Cross") return fr(a[1]*b[2]-a[2]*b[1]) end,
	Lerp = function(a, b, t) a, b = data[a], chk(b, "Vector2", 1, "Lerp") return V2(lerp(a[1],b[1],t), lerp(a[2],b[2],t)) end,
	Abs = function(a) a = data[a] return V2(abs(a[1]), abs(a[2])) end,
	Floor = function(a) a = data[a] return V2(floor(a[1]), floor(a[2])) end,
	Ceil = function(a) a = data[a] return V2(ceil(a[1]), ceil(a[2])) end,
	Sign = function(a) a = data[a] return V2(math.sign(a[1]), math.sign(a[2])) end,
	Max = function(a, b) a, b = data[a], data[b] return V2(math.max(a[1],b[1]), math.max(a[2],b[2])) end,
	Min = function(a, b) a, b = data[a], data[b] return V2(math.min(a[1],b[1]), math.min(a[2],b[2])) end,
	FuzzyEq = function(a, b, e) a, b = data[a], data[b] return fuzzy(a[1],b[1],e) and fuzzy(a[2],b[2],e) end,
	Angle = function(a, b, s) a, b = data[a], data[b] local r = math.atan2(a[1]*b[2]-a[2]*b[1], a[1]*b[1]+a[2]*b[2]) return fr(s and r or abs(r)) end,
}
local mv2 = vclass("Vector2", function(d, k)
	if k == "X" or k == "x" then return d[1] elseif k == "Y" or k == "y" then return d[2]
	elseif k == "Magnitude" or k == "magnitude" then return fr(sqrt(d[1]*d[1]+d[2]*d[2]))
	elseif k == "Unit" or k == "unit" then local m = sqrt(d[1]*d[1]+d[2]*d[2]) return V2(d[1]/m, d[2]/m) end
	return v2m[k]
end, arith("Vector2", function() return V2 end, 2), function(s) local d = data[s] return gs(d[1]) .. ", " .. gs(d[2]) end)
V2 = function(x, y) return mv2{fr(x), fr(y)} end
env.Vector2 = { new = function(x, y) return V2(nm(x, 1), nm(y, 2)) end, zero = V2(0,0), one = V2(1,1), xAxis = V2(1,0), yAxis = V2(0,1) }
local function i16(x) x = floor(x or 0) x = (x + 32768) % 65536 - 32768 return x end
local v3i, v2i
local mv3i = vclass("Vector3int16", function(d, k) return ({X = d[1], Y = d[2], Z = d[3]})[k] end, arith("Vector3int16", function() return v3i end, 3), function(s) local d = data[s] return d[1] .. ", " .. d[2] .. ", " .. d[3] end)
v3i = function(x, y, z) return mv3i{i16(x), i16(y), i16(z)} end
env.Vector3int16 = { new = v3i }
local mv2i = vclass("Vector2int16", function(d, k) return ({X = d[1], Y = d[2]})[k] end, arith("Vector2int16", function() return v2i end, 2), function(s) local d = data[s] return d[1] .. ", " .. d[2] end)
v2i = function(x, y) return mv2i{i16(x), i16(y)} end
env.Vector2int16 = { new = v2i }
local mcf
local function cfn(t) for i = 1, 12 do t[i] = fr(t[i]) end return mcf(t) end
local function cmul(a, b)
	return cfn{
		a[4]*b[1]+a[5]*b[2]+a[6]*b[3]+a[1], a[7]*b[1]+a[8]*b[2]+a[9]*b[3]+a[2], a[10]*b[1]+a[11]*b[2]+a[12]*b[3]+a[3],
		a[4]*b[4]+a[5]*b[7]+a[6]*b[10], a[4]*b[5]+a[5]*b[8]+a[6]*b[11], a[4]*b[6]+a[5]*b[9]+a[6]*b[12],
		a[7]*b[4]+a[8]*b[7]+a[9]*b[10], a[7]*b[5]+a[8]*b[8]+a[9]*b[11], a[7]*b[6]+a[8]*b[9]+a[9]*b[12],
		a[10]*b[4]+a[11]*b[7]+a[12]*b[10], a[10]*b[5]+a[11]*b[8]+a[12]*b[11], a[10]*b[6]+a[11]*b[9]+a[12]*b[12] }
end
local function cinv(a)
	return cfn{ -(a[4]*a[1]+a[7]*a[2]+a[10]*a[3]), -(a[5]*a[1]+a[8]*a[2]+a[11]*a[3]), -(a[6]*a[1]+a[9]*a[2]+a[12]*a[3]),
		a[4], a[7], a[10], a[5], a[8], a[11], a[6], a[9], a[12] }
end
local function rotv(a, v) return V3(a[4]*v[1]+a[5]*v[2]+a[6]*v[3], a[7]*v[1]+a[8]*v[2]+a[9]*v[3], a[10]*v[1]+a[11]*v[2]+a[12]*v[3]) end
local function rmul(a, b)
	local r = {}
	for i = 0, 2 do for j = 0, 2 do r[i*3+j+1] = a[i*3+1]*b[j+1] + a[i*3+2]*b[j+4] + a[i*3+3]*b[j+7] end end
	return r
end
local function rx(t) local c, s = math.cos(t), math.sin(t) return {1,0,0,0,c,-s,0,s,c} end
local function ry(t) local c, s = math.cos(t), math.sin(t) return {c,0,s,0,1,0,-s,0,c} end
local function rz(t) local c, s = math.cos(t), math.sin(t) return {c,-s,0,s,c,0,0,0,1} end
local function fromr(r) return cfn{0,0,0,r[1],r[2],r[3],r[4],r[5],r[6],r[7],r[8],r[9]} end
local function eulx(x, y, z) return fromr(rmul(rmul(rx(x or 0), ry(y or 0)), rz(z or 0))) end
local function euly(x, y, z) return fromr(rmul(rmul(ry(y or 0), rx(x or 0)), rz(z or 0))) end
local function axang(v, t)
	local m = sqrt(v[1]^2+v[2]^2+v[3]^2)
	local x, y, z = v[1]/m, v[2]/m, v[3]/m
	local c, s = math.cos(t), math.sin(t)
	local q = 1 - c
	return fromr{c+x*x*q, x*y*q-z*s, x*z*q+y*s, y*x*q+z*s, c+y*y*q, y*z*q-x*s, z*x*q-y*s, z*y*q+x*s, c+z*z*q}
end
local function norm(a) local m = sqrt(a[1]^2+a[2]^2+a[3]^2) if m == 0 then return {0,0,0} end return {a[1]/m,a[2]/m,a[3]/m} end
local function crs(a, b) return {a[2]*b[3]-a[3]*b[2], a[3]*b[1]-a[1]*b[3], a[1]*b[2]-a[2]*b[1]} end
local function look(p, t, up)
	local z = norm{p[1]-t[1], p[2]-t[2], p[3]-t[3]}
	if z[1] == 0 and z[2] == 0 and z[3] == 0 then return cfn{p[1],p[2],p[3],1,0,0,0,1,0,0,0,1} end
	local x = norm(crs(up or {0,1,0}, z))
	if x[1] == 0 and x[2] == 0 and x[3] == 0 then x = {z[2] < 0 and 0 or 0, 0, z[2] < 0 and -1 or 1} local y = crs(z, x) return cfn{p[1],p[2],p[3],x[1],y[1],z[1],x[2],y[2],z[2],x[3],y[3],z[3]} end
	local y = crs(z, x)
	return cfn{p[1],p[2],p[3],x[1],y[1],z[1],x[2],y[2],z[2],x[3],y[3],z[3]}
end
local function toaxis(a)
	local ang = math.acos(math.clamp((a[4]+a[8]+a[12]-1)/2, -1, 1))
	if ang < 1e-6 then return V3(1,0,0), 0 end
	local v = norm{a[11]-a[9], a[6]-a[10], a[7]-a[5]}
	if v[1] == 0 and v[2] == 0 and v[3] == 0 then v = norm{sqrt(math.max(0,(a[4]+1)/2)), sqrt(math.max(0,(a[8]+1)/2)), sqrt(math.max(0,(a[12]+1)/2))} end
	return V3(v[1],v[2],v[3]), fr(ang)
end
local cfm
cfm = {
	Inverse = function(s) return cinv(data[s]) end,
	ToWorldSpace = function(s, o) return cmul(data[s], data[o]) end,
	ToObjectSpace = function(s, o) return cmul(data[cinv(data[s])], data[o]) end,
	PointToWorldSpace = function(s, v) return s * v end,
	PointToObjectSpace = function(s, v) return cinv(data[s]) * v end,
	VectorToWorldSpace = function(s, v) return rotv(data[s], data[v]) end,
	VectorToObjectSpace = function(s, v) return rotv(data[cinv(data[s])], data[v]) end,
	GetComponents = function(s) return table.unpack(data[s], 1, 12) end,
	components = function(s) return table.unpack(data[s], 1, 12) end,
	ToEulerAnglesXYZ = function(s) local a = data[s] return fr(math.atan2(-a[9], a[12])), fr(math.asin(math.clamp(a[6], -1, 1))), fr(math.atan2(-a[5], a[4])) end,
	ToEulerAnglesYXZ = function(s) local a = data[s] return fr(math.asin(math.clamp(-a[9], -1, 1))), fr(math.atan2(a[6], a[12])), fr(math.atan2(a[7], a[8])) end,
	ToOrientation = function(s) return cfm.ToEulerAnglesYXZ(s) end,
	ToEulerAngles = function(s) return cfm.ToEulerAnglesXYZ(s) end,
	ToAxisAngle = function(s) return toaxis(data[s]) end,
	Orthonormalize = function(s) return s end,
	Lerp = function(s, o, t)
		local a, b = data[s], data[o]
		local rel = cmul(data[cinv(a)], b)
		local ax, an = toaxis(data[rel])
		local r = cmul({0,0,0,table.unpack(a, 4, 12)}, data[axang(data[ax], an * t)])
		local q = data[r]
		return cfn{lerp(a[1],b[1],t), lerp(a[2],b[2],t), lerp(a[3],b[3],t), table.unpack(q, 4, 12)}
	end,
	FuzzyEq = function(s, o, e) local a, b = data[s], data[o] for i = 1, 12 do if not fuzzy(a[i], b[i], e) then return false end end return true end,
	AngleBetween = function(s, o) local _, an = toaxis(data[cmul(data[cinv(data[s])], data[o])]) return an end,
}
mcf = vclass("CFrame", function(d, k)
	if k == "X" or k == "x" then return d[1] elseif k == "Y" or k == "y" then return d[2] elseif k == "Z" or k == "z" then return d[3]
	elseif k == "Position" or k == "p" then return V3(d[1], d[2], d[3])
	elseif k == "Rotation" then return cfn{0,0,0,table.unpack(d, 4, 12)}
	elseif k == "LookVector" or k == "lookVector" then return V3(-d[6], -d[9], -d[12])
	elseif k == "RightVector" or k == "rightVector" or k == "XVector" then return V3(d[4], d[7], d[10])
	elseif k == "UpVector" or k == "upVector" or k == "YVector" then return V3(d[5], d[8], d[11])
	elseif k == "ZVector" then return V3(d[6], d[9], d[12]) end
	return cfm[k] or (k == "inverse" and cfm.Inverse) or (k == "lerp" and cfm.Lerp) or (k == "toObjectSpace" and cfm.ToObjectSpace) or nil
end, {
	__mul = function(a, b)
		if typeof(b) == "CFrame" then return cmul(data[a], data[b]) end
		if typeof(a) == "CFrame" and typeof(b) == "Vector3" then local x, v = data[a], data[b] return V3(x[4]*v[1]+x[5]*v[2]+x[6]*v[3]+x[1], x[7]*v[1]+x[8]*v[2]+x[9]*v[3]+x[2], x[10]*v[1]+x[11]*v[2]+x[12]*v[3]+x[3]) end
		rerror(fmt("invalid argument #2 (Vector3 expected, got %s)", typeof(b)), 2)
	end,
	__add = function(a, b) if typeof(b) ~= "Vector3" then rerror(fmt("invalid argument #2 (Vector3 expected, got %s)", typeof(b)), 2) end local x, v = data[a], data[b] return cfn{x[1]+v[1], x[2]+v[2], x[3]+v[3], table.unpack(x, 4, 12)} end,
	__sub = function(a, b) if typeof(b) ~= "Vector3" then rerror(fmt("invalid argument #2 (Vector3 expected, got %s)", typeof(b)), 2) end local x, v = data[a], data[b] return cfn{x[1]-v[1], x[2]-v[2], x[3]-v[3], table.unpack(x, 4, 12)} end,
	__eq = function(a, b) a, b = data[a], data[b] for i = 1, 12 do if a[i] ~= b[i] then return false end end return true end,
}, function(s) local t = {} for i, v in ipairs(data[s]) do t[i] = gs(v) end return table.concat(t, ", ") end)
local function fromq(x, y, z, qx, qy, qz, qw)
	local m = sqrt(qx*qx+qy*qy+qz*qz+qw*qw)
	qx, qy, qz, qw = qx/m, qy/m, qz/m, qw/m
	return cfn{x, y, z, 1-2*(qy*qy+qz*qz), 2*(qx*qy-qz*qw), 2*(qx*qz+qy*qw), 2*(qx*qy+qz*qw), 1-2*(qx*qx+qz*qz), 2*(qy*qz-qx*qw), 2*(qx*qz-qy*qw), 2*(qy*qz+qx*qw), 1-2*(qx*qx+qy*qy)}
end
CF = { new = function(...)
		local n = select("#", ...)
		local a, b, c = ...
		if n == 0 then return cfn{0,0,0,1,0,0,0,1,0,0,0,1} end
		if typeof(a) == "Vector3" then
			local p = data[a]
			if typeof(b) == "Vector3" then return look(p, data[b]) end
			return cfn{p[1],p[2],p[3],1,0,0,0,1,0,0,0,1}
		end
		if n == 3 then return cfn{nm(a,1),nm(b,2),nm(c,3),1,0,0,0,1,0,0,0,1} end
		if n == 7 then return fromq(...) end
		if n == 12 then return cfn{...} end
		rerror("Invalid number of arguments: " .. n, 2)
	end,
	Angles = eulx, fromEulerAnglesXYZ = eulx, fromEulerAnglesYXZ = euly, fromOrientation = euly, fromEulerAngles = eulx,
	fromAxisAngle = function(v, t) return axang(data[v], t) end,
	lookAt = function(a, b, u) return look(data[a], data[b], u and data[u]) end,
	lookAlong = function(a, dir, u) local p, q = data[a], data[dir] return look(p, {p[1]+q[1], p[2]+q[2], p[3]+q[3]}, u and data[u]) end,
	fromMatrix = function(p, x, y, z) p, x, y = data[p], data[x], data[y] z = z and data[z] or norm(crs(x, y)) return cfn{p[1],p[2],p[3],x[1],y[1],z[1],x[2],y[2],z[2],x[3],y[3],z[3]} end,
	fromRotationBetweenVectors = function(a, b) local x, y = norm(data[a]), norm(data[b]) local c = crs(x, y) return axang(c, math.acos(math.clamp(x[1]*y[1]+x[2]*y[2]+x[3]*y[3], -1, 1))) end,
	identity = cfn{0,0,0,1,0,0,0,1,0,0,0,1} }
env.CFrame = CF
local mc3
local function tohsv(d)
	local r, g, b = d[1], d[2], d[3]
	local mx, mn = math.max(r, g, b), math.min(r, g, b)
	local h, s, v = 0, 0, mx
	local df = mx - mn
	if mx ~= 0 then s = df / mx end
	if df ~= 0 then
		if mx == r then h = (g - b) / df + (g < b and 6 or 0) elseif mx == g then h = (b - r) / df + 2 else h = (r - g) / df + 4 end
		h = h / 6
	end
	return fr(h), fr(s), fr(v)
end
mc3 = vclass("Color3", function(d, k)
	if k == "R" or k == "r" then return d[1] elseif k == "G" or k == "g" then return d[2] elseif k == "B" or k == "b" then return d[3]
	elseif k == "Lerp" or k == "lerp" then return function(a, b, t) a, b = data[a], data[b] return C3(lerp(a[1],b[1],t), lerp(a[2],b[2],t), lerp(a[3],b[3],t)) end
	elseif k == "ToHSV" then return function(a) return tohsv(data[a]) end
	elseif k == "ToHex" or k == "toHex" then return function(a) a = data[a] return fmt("%02x%02x%02x", math.clamp(math.round(a[1]*255),0,255), math.clamp(math.round(a[2]*255),0,255), math.clamp(math.round(a[3]*255),0,255)) end end
end, { __eq = function(a, b) a, b = data[a], data[b] return a[1]==b[1] and a[2]==b[2] and a[3]==b[3] end }, function(s) local d = data[s] return gs(d[1]) .. ", " .. gs(d[2]) .. ", " .. gs(d[3]) end)
C3 = function(r, g, b) return mc3{fr(r), fr(g), fr(b)} end
env.Color3 = { new = function(r, g, b) return C3(nm(r,1), nm(g,2), nm(b,3)) end,
	fromRGB = function(r, g, b) return C3(nm(r,1)/255, nm(g,2)/255, nm(b,3)/255) end,
	fromHSV = function(h, s, v)
		local i = floor(h * 6)
		local f = h * 6 - i
		local p, q, t = v*(1-s), v*(1-f*s), v*(1-(1-f)*s)
		i = i % 6
		if i == 0 then return C3(v,t,p) elseif i == 1 then return C3(q,v,p) elseif i == 2 then return C3(p,v,t) elseif i == 3 then return C3(p,q,v) elseif i == 4 then return C3(t,p,v) end
		return C3(v,p,q)
	end,
	toHSV = function(c) return tohsv(data[c]) end,
	fromHex = function(h)
		h = string.gsub(h, "^#", "")
		if #h == 3 then h = string.gsub(h, "(.)", "%1%1") end
		if not string.match(h, "^%x%x%x%x%x%x$") then rerror("Unable to convert characters to hex value", 2) end
		return C3(tonumber(string.sub(h,1,2),16)/255, tonumber(string.sub(h,3,4),16)/255, tonumber(string.sub(h,5,6),16)/255)
	end }
local mud, mud2
mud = vclass("UDim", function(d, k) return ({Scale = d[1], Offset = d[2]})[k] end, {
	__add = function(a, b) a, b = data[a], data[b] return UD(a[1]+b[1], a[2]+b[2]) end, __sub = function(a, b) a, b = data[a], data[b] return UD(a[1]-b[1], a[2]-b[2]) end,
	__unm = function(a) a = data[a] return UD(-a[1], -a[2]) end, __eq = function(a, b) a, b = data[a], data[b] return a[1]==b[1] and a[2]==b[2] end }, function(s) local d = data[s] return gs(d[1]) .. ", " .. d[2] end)
UD = function(a, b) return mud{fr(a), math.modf(b or 0)} end
env.UDim = { new = function(a, b) return UD(nm(a,1), nm(b,2)) end }
mud2 = vclass("UDim2", function(d, k)
	if k == "X" or k == "Width" then return UD(d[1], d[2]) elseif k == "Y" or k == "Height" then return UD(d[3], d[4])
	elseif k == "Lerp" then return function(a, b, t) a, b = data[a], data[b] return UD2(lerp(a[1],b[1],t), math.round(lerp(a[2],b[2],t)), lerp(a[3],b[3],t), math.round(lerp(a[4],b[4],t))) end end
end, { __add = function(a, b) a, b = data[a], data[b] return UD2(a[1]+b[1], a[2]+b[2], a[3]+b[3], a[4]+b[4]) end,
	__sub = function(a, b) a, b = data[a], data[b] return UD2(a[1]-b[1], a[2]-b[2], a[3]-b[3], a[4]-b[4]) end,
	__unm = function(a) a = data[a] return UD2(-a[1], -a[2], -a[3], -a[4]) end,
	__eq = function(a, b) a, b = data[a], data[b] return a[1]==b[1] and a[2]==b[2] and a[3]==b[3] and a[4]==b[4] end }, function(s) local d = data[s] return "{" .. gs(d[1]) .. ", " .. d[2] .. "}, {" .. gs(d[3]) .. ", " .. d[4] .. "}" end)
UD2 = function(a, b, c, d) return mud2{fr(a), (math.modf(b or 0)), fr(c), (math.modf(d or 0))} end
env.UDim2 = { new = function(a, b, c, d) if typeof(a) == "UDim" then local x, y = data[a], b and data[b] or {0,0} return UD2(x[1], x[2], y[1], y[2]) end return UD2(nm(a,1), nm(b,2), nm(c,3), nm(d,4)) end,
	fromScale = function(a, b) return UD2(a, 0, b, 0) end, fromOffset = function(a, b) return UD2(0, a, 0, b) end }
local function rec(name, fields, methods, ops, tos)
	local mk
	mk = vclass(name, function(d, k) local v = d[k] if v == nil and methods then v = methods[k] end return v end, ops or {
		__eq = function(a, b) a, b = data[a], data[b] for k, v in pairs(a) do if b[k] ~= v then return false end end return true end }, tos)
	return mk
end
local ray
ray = rec("Ray", nil, { ClosestPoint = function(s, p) local d = data[s] local u = d.Direction.Unit local t = (p - d.Origin):Dot(u) if t < 0 then return d.Origin end return d.Origin + u * t end,
	Distance = function(s, p) return (p - s:ClosestPoint(p)).Magnitude end }, nil, function(s) local d = data[s] return "{" .. tostring(d.Origin) .. "}, {" .. tostring(d.Direction) .. "}" end)
local function newray(o, d) local t = {Origin = o or V3(), Direction = d or V3()} if d and d.Magnitude ~= 1 then local r r = ray(t) t.Unit = nil return r end return ray(t) end
env.Ray = { new = newray }
do local old = ray ray = function(t) if t.Direction.Magnitude > 0 then t.Unit = old{Origin = t.Origin, Direction = t.Direction.Unit} end return old(t) end end
local mnr = rec("NumberRange", nil, nil, nil, function(s) local d = data[s] return gs(d.Min) .. " " .. gs(d.Max) .. " " end)
env.NumberRange = { new = function(a, b) if a == nil then rerror("invalid argument #1 to 'new' (number expected, got nil)", 2) end b = b == nil and a or b if a > b then rerror("NumberRange: invalid range", 2) end return mnr{Min = fr(a), Max = fr(b)} end }
local mnk = rec("NumberSequenceKeypoint")
env.NumberSequenceKeypoint = { new = function(t, v, e) return mnk{Time = fr(t), Value = fr(v), Envelope = fr(e or 0)} end }
local mns = vclass("NumberSequence", function(d, k) if k == "Keypoints" then return table.clone(d) end end, { __eq = function(a, b) a, b = data[a], data[b] if #a ~= #b then return false end for i, v in ipairs(a) do if v ~= b[i] then return false end end return true end })
env.NumberSequence = { new = function(a, b)
	if rtype(a) == "table" and not rawT[a] then if #a < 2 then rerror("NumberSequence: requires at least 2 keypoints", 2) end if a[1].Time ~= 0 or a[#a].Time ~= 1 then rerror("NumberSequence: keypoints must start at time 0 and end at time 1", 2) end return mns(table.clone(a)) end
	nm(a, 1) b = b == nil and a or b
	return mns{env.NumberSequenceKeypoint.new(0, a), env.NumberSequenceKeypoint.new(1, b)} end }
local mck = rec("ColorSequenceKeypoint")
env.ColorSequenceKeypoint = { new = function(t, v) chk(v, "Color3", 2, "new") return mck{Time = fr(t), Value = v} end }
local mcs = vclass("ColorSequence", function(d, k) if k == "Keypoints" then return table.clone(d) end end, { __eq = function(a, b) a, b = data[a], data[b] if #a ~= #b then return false end for i, v in ipairs(a) do if v ~= b[i] then return false end end return true end })
env.ColorSequence = { new = function(a, b)
	if rtype(a) == "table" and not rawT[a] then if #a < 2 then rerror("ColorSequence: requires at least 2 keypoints", 2) end return mcs(table.clone(a)) end
	chk(a, "Color3", 1, "new") b = b or a
	return mcs{env.ColorSequenceKeypoint.new(0, a), env.ColorSequenceKeypoint.new(1, b)} end }
local mrect = rec("Rect")
env.Rect = { new = function(a, b, c, d) if typeof(a) == "Vector2" then a, b, c, d = a.X, a.Y, b.X, b.Y end a, b, c, d = a or 0, b or 0, c or 0, d or 0 if a > c then a, c = c, a end if b > d then b, d = d, b end return mrect{Min = V2(a, b), Max = V2(c, d), Width = c - a, Height = d - b} end }
local mr3i = rec("Region3int16")
env.Region3int16 = { new = function(a, b) return mr3i{Min = a, Max = b} end }
local mr3
mr3 = vclass("Region3", function(d, k)
	if k == "Size" then return d[2] - d[1] elseif k == "CFrame" then return CF.new((d[1] + d[2]) / 2)
	elseif k == "ExpandToGrid" then return function(s, r)
		local a, b = data[data[s][1]], data[data[s][2]]
		return mr3{ V3(floor(a[1]/r)*r, floor(a[2]/r)*r, floor(a[3]/r)*r), V3(ceil(b[1]/r)*r, ceil(b[2]/r)*r, ceil(b[3]/r)*r) } end end
end)
env.Region3 = { new = function(a, b) chk(a, "Vector3", 1, "new") chk(b, "Vector3", 2, "new") return mr3{a, b} end }
local ecache, enums = {}, {}
local mkenumitem
local Enum
local function enumitem(et, n)
	if et == "RaycastFilterType" then n = n == "Blacklist" and "Exclude" or n == "Whitelist" and "Include" or n end
	local list = __RAPI.enums[et]
	if not list or list[n] == nil then return nil end
	local k = et .. "." .. n
	if ecache[k] then return ecache[k] end
	local val = list[n]
	local e = tag(setmetatable({}, { __index = function(_, q)
		if q == "Name" then return n elseif q == "EnumType" then return Enum[et] elseif q == "Value" then return val
		elseif q == "IsA" then return function(_, x) return x == et end end
		rerror(tostring(q) .. " is not a valid member of \"Enum." .. k .. "\"", 2) end,
		__newindex = function(_, q) rerror(tostring(q) .. " cannot be assigned to", 2) end,
		__tostring = function() return "Enum." .. k end, __metatable = "The metatable is locked" }), "EnumItem")
	ecache[k] = e
	return e
end
local function enumval(et, v) for n, x in pairs(__RAPI.enums[et] or {}) do if x == v then return enumitem(et, n) end end end
Enum = tag(setmetatable({}, { __index = function(_, et)
	if et == "GetEnums" then return function() local r = {} for n in pairs(__RAPI.enums) do r[#r+1] = Enum[n] end return r end end
	if not __RAPI.enums[et] then rerror(tostring(et) .. " is not a valid member of \"Enum\"", 2) end
	if not enums[et] then
		enums[et] = tag(setmetatable({}, { __index = function(_, n)
			if n == "GetEnumItems" then return function() local r = {} for q in pairs(__RAPI.enums[et]) do r[#r+1] = enumitem(et, q) end table.sort(r, function(a, b) return a.Value < b.Value end) return r end
			elseif n == "FromName" then return function(_, q) return enumitem(et, q) end
			elseif n == "FromValue" then return function(_, q) return enumval(et, q) end end
			local e = rtype(n) == "string" and enumitem(et, n)
			if not e then rerror(tostring(n) .. " is not a valid member of \"Enum." .. et .. "\"", 2) end
			return e
		end, __newindex = function(_, q) rerror(tostring(q) .. " cannot be assigned to", 2) end, __tostring = function() return et end, __metatable = "The metatable is locked" }), "Enum")
	end
	return enums[et]
end, __newindex = function(_, q) rerror(tostring(q) .. " cannot be assigned to", 2) end, __tostring = function() return "Enums" end, __metatable = "The metatable is locked" }), "Enums")
env.Enum = Enum
local mti = rec("TweenInfo", nil, nil, nil, function(s) local d = data[s] return fmt("Time:%s DelayTime:%s RepeatCount:%s Reverses:%s EasingDirection:%s EasingStyle:%s", gs(d.Time), gs(d.DelayTime), d.RepeatCount, d.Reverses and "True" or "False", d.EasingDirection.Name, d.EasingStyle.Name) end)
env.TweenInfo = { new = function(t, s, d, r, rv, dl) return mti{Time = fr(t or 1), EasingStyle = s or Enum.EasingStyle.Quad, EasingDirection = d or Enum.EasingDirection.Out, RepeatCount = r or 0, Reverses = rv or false, DelayTime = fr(dl or 0)} end }
local mbc
mbc = vclass("BrickColor", function(d, k)
	if k == "Name" or k == "name" then return d.name elseif k == "Number" or k == "number" then return d.num elseif k == "Color" or k == "color" then return d.col elseif k == "r" then return d.col.R elseif k == "g" then return d.col.G elseif k == "b" then return d.col.B end
end, { __eq = function(a, b) return data[a].num == data[b].num end }, function(s) return data[s].name end)
local bcol = { [1]={242,243,243},[5]={215,197,154},[9]={232,186,200},[11]={128,187,219},[18]={204,142,105},[21]={196,40,28},[23]={13,105,172},[24]={245,205,48},[26]={27,42,53},[28]={40,127,71},[29]={161,196,140},[37]={75,151,75},[38]={160,95,53},[45]={180,210,228},[101]={218,134,122},[102]={110,153,202},[104]={107,50,124},[105]={226,155,64},[106]={218,133,65},[107]={0,143,156},[119]={164,189,71},[125]={234,184,146},[135]={116,134,157},[141]={39,70,45},[151]={120,144,130},[153]={149,121,119},[192]={105,64,40},[194]={163,162,165},[199]={99,95,98},[208]={229,228,223},[217]={124,92,70},[226]={253,234,141},[1001]={248,248,248},[1002]={205,205,205},[1003]={17,17,17},[1004]={255,0,0},[1009]={255,255,0},[1010]={0,0,255},[1011]={0,32,96},[1013]={4,175,236},[1019]={0,255,255},[1020]={0,255,0},[1032]={255,0,191} }
local bcc = {}
local function brick(n)
	if not __RAPI.brick[n] then n = 194 end
	if not bcc[n] then local c = bcol[n] or {163,162,165} bcc[n] = mbc{num = n, name = __RAPI.brick[n], col = env.Color3.fromRGB(c[1], c[2], c[3])} end
	return bcc[n]
end
local function brickn(s) for k, v in pairs(__RAPI.brick) do if v == s then return brick(k) end end return brick(194) end
env.BrickColor = { new = function(a, b, c)
	if rtype(a) == "string" then return brickn(a) end
	if typeof(a) == "Color3" then a, b, c = a.R, a.G, a.B end
	if b then local best, bd for k, v in pairs(bcol) do local d = (v[1]/255-a)^2+(v[2]/255-b)^2+(v[3]/255-c)^2 if not bd or d < bd then best, bd = k, d end end return brick(best) end
	return brick(a) end,
	palette = function(i) return brick(({[0]=141})[i] or 194) end, random = function() return brick(21) end,
	Red = function() return brick(21) end, Blue = function() return brick(23) end, Yellow = function() return brick(24) end, White = function() return brick(1) end, Black = function() return brick(26) end, Green = function() return brick(28) end, Gray = function() return brick(194) end, DarkGray = function() return brick(199) end }
env.BrickColor.Name = nil
local function mul32(a, b) local ah, al = floor(a / 65536), a % 65536 local bh, bl = floor(b / 65536), b % 65536 local ll = al * bl local m = ah * bl + al * bh local lo = ll + (m % 65536) * 65536 local hi = ah * bh + floor(m / 65536) + floor(lo / 4294967296) return hi, lo % 4294967296 end
local mrand
mrand = vclass("Random", function(d, k)
	if k == "NextNumber" then return function(s, a, b) a, b = a or 0, b or 1 return a + (b - a) * data[s].n() end
	elseif k == "NextInteger" then return function(s, a, b) if a > b then rerror("invalid argument #2 to 'NextInteger' (interval is empty)", 2) end return a + (mul32(b - a + 1, data[s].u())) end
	elseif k == "NextUnitVector" then return function(s) local z, t = data[s].n() * 2 - 1, data[s].n() * 2 * math.pi local r = sqrt(1 - z*z) return V3(r*math.cos(t), r*math.sin(t), z) end
	elseif k == "Shuffle" then return function(s, t) for i = #t, 2, -1 do local j = 1 + floor(i * data[s].n()) t[i], t[j] = t[j], t[i] end end
	elseif k == "Clone" then return function(s) return mrand(data[s].c()) end end
end)
local function gen(seed, hi0, lo0)
	local hi, lo = 0, 0
	local o = {}
	local function nx()
		local oh, ol = hi, lo
		local ph, pl = mul32(ol, 1284865837)
		local _, x = mul32(ol, 1481765933)
		local _, y = mul32(oh, 1284865837)
		ph = (ph + x + y) % 4294967296
		pl = pl + 105
		if pl >= 4294967296 then pl = pl - 4294967296 ph = (ph + 1) % 4294967296 end
		hi, lo = ph, pl
		local sh = bit32.rshift(oh, 18)
		local sl = bit32.bor(bit32.rshift(ol, 18), bit32.lshift(oh, 14))
		local xh, xl = bit32.bxor(sh, oh), bit32.bxor(sl, ol)
		local xs = bit32.bor(bit32.rshift(xl, 27), bit32.lshift(xh, 5))
		return bit32.rrotate(xs, bit32.rshift(oh, 27))
	end
	if hi0 then hi, lo = hi0, lo0 else
		nx()
		local l = lo + seed % 4294967296
		hi = (hi + floor(seed / 4294967296) + floor(l / 4294967296)) % 4294967296
		lo = l % 4294967296
		nx()
	end
	o.u = nx
	o.n = function() local a = nx() local b = nx() return (b + a / 4294967296) / 4294967296 end
	o.c = function() return gen(0, hi, lo) end
	return o
end
env.Random = { new = function(s) return mrand(gen(s and floor(s) or 7919)) end }
local mfont = rec("Font", nil, nil, nil, function(s) local d = data[s] return "Font { Family = " .. d.Family .. ", Weight = " .. d.Weight.Name .. ", Style = " .. d.Style.Name .. " }" end)
env.Font = { new = function(f, w, s) return mfont{Family = f, Weight = w or Enum.FontWeight.Regular, Style = s or Enum.FontStyle.Normal, Bold = (w ~= nil and w.Value >= 600)} end }
env.Font.fromEnum = function(e) return env.Font.new("rbxasset://fonts/families/" .. e.Name .. ".json") end
env.Font.fromName = function(n, w, s) return env.Font.new("rbxasset://fonts/families/" .. n .. ".json", w, s) end
env.Font.fromId = function(n, w, s) return env.Font.new("rbxassetid://" .. n, w, s) end
local mpp = rec("PhysicalProperties")
env.PhysicalProperties = { new = function(a, b, c, d, e) if typeof(a) == "EnumItem" then a, b, c, d, e = 0.7, 0.3, 0.5, 1, 1 end return mpp{Density = fr(a), Friction = fr(b), Elasticity = fr(c), FrictionWeight = fr(d or 1), ElasticityWeight = fr(e or 1)} end }
local function setrec(name, keys, et)
	local mk = rec(name)
	return { new = function(...) local d = {} for _, k in ipairs(keys) do d[k] = false end for _, e in ipairs{...} do d[e.Name] = true end return mk(d) end }
end
env.Faces = setrec("Faces", {"Top","Bottom","Left","Right","Back","Front"})
env.Axes = setrec("Axes", {"X","Y","Z","Top","Bottom","Left","Right","Back","Front"})
local mpw = rec("PathWaypoint")
env.PathWaypoint = { new = function(p, a, l) return mpw{Position = p or V3(), Action = a or Enum.PathWaypointAction.Walk, Label = l or ""} end }
local mdt
local function isodays(y, m, d) y = m <= 2 and y - 1 or y local e = floor(y / 400) local yo = y - e * 400 local doy = floor((153 * (m + (m > 2 and -3 or 9)) + 2) / 5) + d - 1 return e * 146097 + yo * 365 + floor(yo / 4) - floor(yo / 100) + doy - 719468 end
mdt = vclass("DateTime", function(d, k)
	if k == "UnixTimestamp" then return floor(d.ms / 1000) elseif k == "UnixTimestampMillis" then return d.ms
	elseif k == "ToIsoDate" then return function(s) return os.date("!%Y-%m-%dT%H:%M:%SZ", floor(data[s].ms / 1000)) end
	elseif k == "ToUniversalTime" or k == "ToLocalTime" then return function(s) local t = os.date("!*t", floor(data[s].ms / 1000)) return {Year = t.year, Month = t.month, Day = t.day, Hour = t.hour, Minute = t.min, Second = t.sec, Millisecond = data[s].ms % 1000} end
	elseif k == "FormatUniversalTime" or k == "FormatLocalTime" then return function(s, f)
		local t = os.date("!*t", floor(data[s].ms / 1000))
		f = string.gsub(f, "YYYY", fmt("%04d", t.year)) f = string.gsub(f, "MM", fmt("%02d", t.month)) f = string.gsub(f, "DD", fmt("%02d", t.day)) f = string.gsub(f, "HH", fmt("%02d", t.hour)) f = string.gsub(f, "mm", fmt("%02d", t.min)) f = string.gsub(f, "ss", fmt("%02d", t.sec))
		return f end end
end, { __eq = function(a, b) return data[a].ms == data[b].ms end }, function(s) return tostring(data[s].ms) end)
env.DateTime = { now = function() return mdt{ms = os.time() * 1000} end, fromUnixTimestamp = function(t) return mdt{ms = t * 1000} end, fromUnixTimestampMillis = function(t) return mdt{ms = t} end,
	fromUniversalTime = function(y, m, d, h, mi, s, ms) return mdt{ms = (isodays(y or 1970, m or 1, d or 1) * 86400 + (h or 0) * 3600 + (mi or 0) * 60 + (s or 0)) * 1000 + (ms or 0)} end,
	fromIsoDate = function(s) local y, m, d, h, mi, sc = string.match(s, "^(%d+)-(%d+)-(%d+)T(%d+):(%d+):(%d+)") if not y then return nil end return mdt{ms = (isodays(tonumber(y), tonumber(m), tonumber(d)) * 86400 + h * 3600 + mi * 60 + sc) * 1000} end }
env.DateTime.fromLocalTime = env.DateTime.fromUniversalTime
local function params(name, defs)
	return { new = function()
		local d = {}
		for k, v in pairs(defs) do if rtype(v) == "table" and not rawT[v] then v = table.clone(v) end d[k] = v end
		local opt = name ~= "CatalogSearchParams"
		local o = tag(setmetatable({}, { __index = function(_, k)
			if opt and (k == "IncludeInstances" or k == "ExcludeInstances") then return d[k] and table.clone(d[k]) or nil end
			if k == "AddToFilter" and name ~= "CatalogSearchParams" then return function(_, i) local l = table.clone(d.FilterDescendantsInstances) if typeof(i) == "Instance" then l[#l+1] = i else for _, x in ipairs(i) do l[#l+1] = x end end d.FilterDescendantsInstances = l end end
			local v = d[k]
			if v == nil then rerror(tostring(k) .. " is not a valid member of " .. name, 2) end
			if rtype(v) == "table" and not rawT[v] then return table.clone(v) end
			return v end,
			__newindex = function(_, k, v)
				if opt and (k == "IncludeInstances" or k == "ExcludeInstances") then if v ~= nil and rtype(v) ~= "table" then rerror("invalid argument #3 (table expected, got " .. typeof(v) .. ")", 2) end d[k] = v and table.clone(v) return end
				if defs[k] == nil then rerror(tostring(k) .. " is not a valid member of " .. name, 2) end
				if typeof(v) ~= typeof(defs[k]) then rerror(fmt("invalid argument #3 (%s expected, got %s)", typeof(defs[k]), typeof(v)), 2) end
				d[k] = v end, __tostring = function() return name end, __metatable = "The metatable is locked" }), name)
		data[o] = d
		return o
	end }
end
env.RaycastParams = params("RaycastParams", { FilterDescendantsInstances = {}, FilterType = Enum.RaycastFilterType.Exclude, IgnoreWater = false, CollisionGroup = "Default", RespectCanCollide = false, BruteForceAllSlow = false })
env.OverlapParams = params("OverlapParams", { FilterDescendantsInstances = {}, FilterType = Enum.RaycastFilterType.Exclude, MaxParts = 0, CollisionGroup = "Default", RespectCanCollide = false, BruteForceAllSlow = false, Tolerance = 0 })
env.CatalogSearchParams = params("CatalogSearchParams", { SearchKeyword = "", MinPrice = 0, MaxPrice = 2147483647, Limit = 30, CreatorName = "", IncludeOffSale = false, AssetTypes = {}, BundleTypes = {} })
local mdw = rec("DockWidgetPluginGuiInfo")
env.DockWidgetPluginGuiInfo = { new = function(a, b, c, x, y, mx, my) return mdw{InitialDockState = a or Enum.InitialDockState.Right, InitialEnabled = b or false, InitialEnabledShouldOverrideRestore = c or false, FloatingXSize = x or 0, FloatingYSize = y or 0, MinWidth = mx or 0, MinHeight = my or 0} end }
local mfk = rec("FloatCurveKey")
env.FloatCurveKey = { new = function(t, v, i) return mfk{Time = t, Value = v, Interpolation = i or Enum.KeyInterpolationMode.Constant, LeftTangent = 0, RightTangent = 0} end }
local mrk = rec("RotationCurveKey")
env.RotationCurveKey = { new = function(t, v, i) return mrk{Time = t, Value = v, Interpolation = i or Enum.KeyInterpolationMode.Constant, LeftTangent = 0, RightTangent = 0} end }
local mct = rec("Content")
env.Content = { fromUri = function(u) return mct{Uri = u, SourceType = Enum.ContentSourceType.Uri} end, fromObject = function(o) return mct{Object = o, SourceType = Enum.ContentSourceType.Object} end, none = mct{SourceType = Enum.ContentSourceType.None} }
local msc = rec("SecurityCapabilities")
env.SecurityCapabilities = { new = function() return msc{} end }
local mp2 = rec("Path2DControlPoint", nil, nil, nil, function(s) local d = data[s] return "{" .. tostring(d.Position) .. ", " .. tostring(d.LeftTangent) .. ", " .. tostring(d.RightTangent) .. "}" end)
env.utf8 = table.clone(utf8)
env.utf8.nfcnormalize, env.utf8.nfdnormalize = __NFC, __NFD
env.utf8.graphemes = function(s, a, b)
	local p, e = a or 1, b or #s
	return function()
		if p > e then return nil end
		local q = p
		p = p + 1
		while p <= e do
			local c = string.byte(s, p)
			if c >= 0x80 and c < 0xC0 then p = p + 1
			else
				local ok, u = pcall(utf8.codepoint, s, p)
				if ok and (u >= 0x300 and u <= 0x36F or u == 0x200D or u >= 0xFE00 and u <= 0xFE0F) then p = p + 1 else break end
			end
		end
		return q, p - 1
	end
end
env.Path2DControlPoint = { new = function(p, l, r) return mp2{Position = p or UD2(), LeftTangent = l or UD2(), RightTangent = r or UD2()} end }
local mvk = rec("ValueCurveKey")
env.ValueCurveKey = { new = function(t, v, i) return mvk{Time = t, Value = v, Interpolation = i or Enum.KeyInterpolationMode.Constant} end }
local mih = rec("InstanceHandle", nil, { Get = function(s) return data[s].i end, Wait = function(s) return data[s].i end })
env.InstanceHandle = { new = function(i) return mih{i = i} end }
local function sht(t) local d = {} for k, v in pairs(t or {}) do d[k] = rtype(v) == "table" and not rawT[v] and sht(v) or v end return tag(setmetatable({}, { __index = d, __newindex = function(_, k, v) d[k] = v end, __iter = function() return next, d end, __len = function() return #d end, __tostring = function() return "SharedTable" end, __metatable = "The metatable is locked" }), "SharedTable") end
env.SharedTable = { new = sht, clear = function(s) for k in s do s[k] = nil end end, size = function(s) local n = 0 for _ in s do n = n + 1 end return n end, isFrozen = function() return false end, clone = function(s) local t = {} for k, v in s do t[k] = v end return sht(t) end,
	cloneAndFreeze = function(s) local t = {} for k, v in s do t[k] = v end return sht(t) end, increment = function(s, k, n) local o = s[k] s[k] = o + n return o end, update = function(s, k, f) s[k] = f(s[k]) end }
env.require = function(m) if typeof(m) ~= "Instance" and rtype(m) ~= "number" then rerror("Attempted to call require with invalid argument(s).", 2) end return {} end
__H.queue = {}
local timenow = 0
__H.steps = 0
local cur
local function resume(c, ...)
	local r = table.pack(coroutine.resume(c, ...))
	if not r[1] and __H.onerror then __H.onerror(r[2]) end
	return r
end
local function sched(t, c, ...) table.insert(__H.queue, {t = timenow + (t or 0), c = c, a = table.pack(...), n = #__H.queue}) end
local function mkthread(f, name) if rtype(f) == "thread" then return f end if rtype(f) ~= "function" then rerror("invalid argument #1 to '" .. name .. "' (function or thread expected)", 3) end return coroutine.create(f) end
env.task = {
	spawn = function(f, ...) local c = mkthread(f, "spawn") resume(c, ...) return c end,
	defer = function(f, ...) local c = mkthread(f, "defer") sched(0, c, ...) return c end,
	delay = function(t, f, ...) if rtype(t) ~= "number" then rerror("invalid argument #1 to 'delay' (number expected, got " .. typeof(t) .. ")", 2) end local c = mkthread(f, "delay") sched(t, c, ...) return c end,
	wait = function(t)
		if t ~= nil and rtype(t) ~= "number" then rerror("invalid argument #1 to 'wait' (number expected, got " .. typeof(t) .. ")", 2) end
		t = math.max(t or 0, 1/60)
		if coroutine.isyieldable() and __H.sched then sched(t, coroutine.running(), t) return coroutine.yield() end
		timenow = timenow + t
		return t end,
	cancel = function(c) if rtype(c) ~= "thread" then rerror("invalid argument #1 to 'cancel' (thread expected, got " .. typeof(c) .. ")", 2) end for i = #__H.queue, 1, -1 do if __H.queue[i].c == c then table.remove(__H.queue, i) end end rpcall(coroutine.close, c) end,
	synchronize = function() end, desynchronize = function() end }
__H.runqueue = function(maxt, maxn)
	local n = 0
	while #__H.queue > 0 and n < maxn do
		local b
		for i, q in ipairs(__H.queue) do if not b or q.t < __H.queue[b].t then b = i end end
		if __H.queue[b].t > maxt then break end
		local q = table.remove(__H.queue, b)
		timenow = math.max(timenow, q.t)
		n = n + 1
		if coroutine.status(q.c) == "suspended" then resume(q.c, table.unpack(q.a, 1, q.a.n)) end
	end
end
env.spawn = function(f, ...) sched(0, mkthread(f, "spawn"), 0, 0) end
env.delay = function(t, f) sched(t, mkthread(f, "delay"), 0, 0) end
env.wait = function(t) return env.task.wait(t), timenow end
env.Wait, env.Spawn, env.Delay = env.wait, env.spawn, env.delay
env.elapsedTime = function() return os.clock() end
env.ElapsedTime = env.elapsedTime
env.tick = function() return os.time() + (os.clock() % 1) end
env.time = function() return os.clock() end
env.version = function() return "0.751.0.7511587" end
env.settings = function() return tag({}, "GlobalSettings") end
env.UserSettings = function() return env.game:GetService("UserSettings") end
env.printidentity = function(p) env.print((p or "Current identity is") .. " 2") end
env.warn = function(...) if __H.onwarn then __H.onwarn(...) end end
env.stats = function() return env.game:GetService("Stats") end
env.shared = {}
env._G = {}
local mconn = vclass("RBXScriptConnection", function(d, k)
	if k == "Connected" then return d.Connected elseif k == "Disconnect" or k == "disconnect" then return function(s) data[s].Connected = false end end
end, {}, function() return "Connection" end)
local msig
msig = vclass("RBXScriptSignal", function(d, k)
	if k == "Connect" or k == "connect" or k == "ConnectParallel" or k == "Once" then
		return function(s, f)
			if typeof(s) ~= "RBXScriptSignal" then rerror("Expected ':' not '.' calling member function " .. k, 2) end
			if rtype(f) ~= "function" then rerror("Attempt to connect failed: Passed value is not a function", 2) end
			local c = mconn{Connected = true, f = f, once = k == "Once"}
			table.insert(data[s].list, c)
			if __H.onconnect then __H.onconnect(data[s], f, c) end
			return c end
	elseif k == "Wait" or k == "wait" then return function(s)
		if coroutine.isyieldable() and __H.sched then table.insert(data[s].waiters, coroutine.running()) return coroutine.yield() end
		if data[s].stub then return table.unpack(data[s].stub) end return 1/60 end end
end, {}, function(s) return "Signal " .. data[s].name end)
local function signal(n, stub) return msig{name = n, list = {}, waiters = {}, stub = stub} end
__H.fire = function(s, ...)
	local d = data[s]
	for _, c in ipairs(table.clone(d.list)) do local q = data[c] if q.Connected then if q.once then q.Connected = false end resume(coroutine.create(q.f), ...) end end
	local w = d.waiters
	d.waiters = {}
	for _, c in ipairs(w) do resume(c, ...) end
end
local fire = __H.fire
local function cls(n) return __RAPI.classes[n] end
local function isa(c, t) while c do if c == t then return true end local d = cls(c) c = d and d[1] end return t == "Instance" or t == "Object" end
local function findin(c, slot, k) while c do local d = cls(c) if not d then return nil end local v = d[slot][k] if v ~= nil then return v end c = d[1] end end
local evcache = {}
local function hasevent(c, k)
	while c do
		local d = cls(c)
		if not d then return false end
		if not evcache[c] then local t = {} for _, e in ipairs(d[5]) do t[e] = true end evcache[c] = t end
		if evcache[c][k] then return true end
		c = d[1]
	end
	return false
end
local function mkval(v)
	if rtype(v) ~= "table" then return v end
	local t = v[1]
	if t == "E" then return enumval(v[2], v[3])
	elseif t == "Vector3" then return V3(v[2], v[3], v[4]) elseif t == "Vector2" then return V2(v[2], v[3]) elseif t == "Color3" then return C3(v[2], v[3], v[4])
	elseif t == "C8" then return env.Color3.fromRGB(v[2], v[3], v[4]) elseif t == "UDim" then return UD(v[2], v[3]) elseif t == "UDim2" then return UD2(v[2], v[3], v[4], v[5])
	elseif t == "CFrame" then return CF.new(table.unpack(v, 2, 13)) elseif t == "NumberRange" then return env.NumberRange.new(v[2], v[3]) elseif t == "BrickColor" then return brick(v[2])
	elseif t == "Rect" then return env.Rect.new(v[2], v[3], v[4], v[5]) elseif t == "Vector3int16" then return v3i(v[2], v[3], v[4])
	elseif t == "NS" then local k = {} for i = 2, #v, 3 do k[#k+1] = env.NumberSequenceKeypoint.new(v[i], v[i+1], v[i+2]) end return env.NumberSequence.new(k)
	elseif t == "CS" then local k = {} for i = 2, #v, 4 do k[#k+1] = env.ColorSequenceKeypoint.new(v[i], C3(v[i+1], v[i+2], v[i+3])) end return env.ColorSequence.new(k) end
end
local zero = { Bool = false, Float32 = 0, Float64 = 0, Int32 = 0, Int64 = 0, String = "", ContentId = "", Content = "", ProtectedString = "", BinaryString = "" }
local function deftype(t)
	if zero[t] ~= nil then return zero[t] end
	if string.sub(t, 1, 1) == "E" and __RAPI.enums[string.sub(t, 2)] then return enumval(string.sub(t, 2), 0) end
	if t == "Vector3" then return V3() elseif t == "Vector2" then return V2() elseif t == "CFrame" then return CF.new() elseif t == "Color3" or t == "Color3uint8" then return C3() elseif t == "UDim2" then return UD2() elseif t == "UDim" then return UD()
	elseif t == "BrickColor" then return brick(194) elseif t == "Font" then return env.Font.new("rbxasset://fonts/families/SourceSansPro.json") elseif t == "Rect" then return env.Rect.new() elseif t == "NumberRange" then return env.NumberRange.new(0) end
	return nil
end
local want = { Bool = "boolean", Float32 = "number", Float64 = "number", Int32 = "number", Int64 = "number", String = "string", ContentId = "string", Vector3 = "Vector3", Vector2 = "Vector2", CFrame = "CFrame", Color3 = "Color3", Color3uint8 = "Color3", UDim2 = "UDim2", UDim = "UDim", BrickColor = "BrickColor", NumberRange = "NumberRange", NumberSequence = "NumberSequence", ColorSequence = "ColorSequence", Rect = "Rect", Font = "Font" }
local mkinst
local im = {}
local mcache = {}
local function member(o, d, k)
	if d.props[k] ~= nil then return d.props[k] end
	if k == "Parent" then return d.Parent end
	if k == "ClassName" or k == "className" then return d.ClassName end
	if k == "Changed" or hasevent(d.ClassName, k) then
		if not d.sigs[k] then d.sigs[k] = signal(k) end
		return d.sigs[k]
	end
	local ck = d.ClassName .. "\0" .. tostring(k)
	if mcache[ck] then return mcache[ck] end
	local own = __H.methods[d.ClassName]
	local f
	local c = d.ClassName
	while c and not f do f = __H.methods[c] and __H.methods[c][k] c = cls(c) and cls(c)[1] end
	f = f or im[k]
	local r = findin(d.ClassName, 4, k)
	if f or r then
		local g = function(s, ...)
			if typeof(s) ~= "Instance" then rerror("Expected ':' not '.' calling member function " .. k, 2) end
			if f then return f(s, ...) end
			if r == "" then return end
			if r == "b" then return false elseif r == "0" then return 0 elseif r == "s" then return "" elseif r == "t" then return {} elseif r == "n" then return nil elseif r == "E" then return signal(k) end
			local x = string.sub(r, 1, 1)
			if x == "D" then return deftype(string.sub(r, 2)) elseif x == "I" then return mkinst(string.sub(r, 2)) end
			return nil
		end
		if debug and debug.info and __H.native then __H.native[g] = k end
		mcache[ck] = g
		return g
	end
	local t = findin(d.ClassName, 3, k)
	if t then
		local ty = string.gsub(t, "!$", "")
		if ty == "Ref" then
			return nil, true
		end
		local def = cls(d.ClassName)[3] and findin(d.ClassName, 6, k)
		return deftype(ty), true
	end
	for _, c in ipairs(d.children) do if data[c].props.Name == k then return c end end
	return nil, false
end
local imt = {}
imt.__index = function(s, k)
	local d = data[s]
	local v, known = member(s, d, k)
	if v == nil and not known and k ~= "Parent" then
		if __H.onindex then local r = __H.onindex(s, k, d.ClassName) if r ~= nil then return r end end
		rerror(tostring(k) .. " is not a valid member of " .. d.ClassName .. " \"" .. im.GetFullName(s) .. "\"", 2)
	end
	return v
end
local function setparent(s, v)
	local d = data[s]
	if v ~= nil and typeof(v) ~= "Instance" then rerror("invalid argument #3 (Instance expected, got " .. typeof(v) .. ")", 3) end
	if d.locked then rerror("The Parent property of " .. d.props.Name .. " is locked, current parent: " .. (d.Parent and data[d.Parent].props.Name or "NULL") .. ", new parent " .. (v and data[v].props.Name or "NULL"), 3) end
	if v == s then rerror("Attempt to set " .. d.props.Name .. " as its own parent", 3) end
	local a = v
	while a do if a == s then rerror("Attempt to set parent of " .. im.GetFullName(s) .. " to " .. im.GetFullName(v) .. " would result in circular reference", 3) end a = data[a].Parent end
	local old = d.Parent
	if old == v then return end
	if old then local l = data[old].children local i = table.find(l, s) if i then table.remove(l, i) end end
	d.Parent = v
	if v then table.insert(data[v].children, s) end
	if old and data[old].sigs.ChildRemoved then fire(data[old].sigs.ChildRemoved, s) end
	if v and data[v].sigs.ChildAdded then fire(data[v].sigs.ChildAdded, s) end
	local p = v
	while p do if data[p].sigs.DescendantAdded then fire(data[p].sigs.DescendantAdded, s) end p = data[p].Parent end
	if d.sigs.AncestryChanged then fire(d.sigs.AncestryChanged, s, v) end
end
local function changed(s, k, v)
	local d = data[s]
	if d.psig and d.psig[k] then fire(d.psig[k]) end
	if d.sigs.Changed then if d.isval then if k == "Value" then fire(d.sigs.Changed, v) end else fire(d.sigs.Changed, k) end end
end
imt.__newindex = function(s, k, v)
	local d = data[s]
	if k == "Parent" then setparent(s, v) changed(s, k, v) if __H.onset then __H.onset(s, k, v) end return end
	if k == "ClassName" then rerror("Unable to assign property ClassName. Property is read only", 2) end
	local t = findin(d.ClassName, 3, k)
	if not t then
		if findin(d.ClassName, 4, k) or hasevent(d.ClassName, k) or im[k] then rerror(tostring(k) .. " is not a valid member of " .. d.ClassName .. " \"" .. im.GetFullName(s) .. "\"", 2) end
		rerror(tostring(k) .. " is not a valid member of " .. d.ClassName .. " \"" .. im.GetFullName(s) .. "\"", 2)
	end
	if string.sub(t, -1) == "!" then rerror("Unable to assign property " .. k .. ". Property is read only", 2) end
	if string.sub(t, 1, 1) == "E" and __RAPI.enums[string.sub(t, 2)] then
		local en = string.sub(t, 2)
		local r
		if typeof(v) == "EnumItem" then if tostring(v.EnumType) == en then r = v end elseif rtype(v) == "string" then r = enumitem(en, v) elseif rtype(v) == "number" then r = enumval(en, v) end
		if not r then rerror(fmt("Unable to assign property %s. EnumItem of type Enum.%s expected, got %s", k, en, typeof(v) == "EnumItem" and "EnumItem of type Enum." .. tostring(v.EnumType) or typeof(v)), 2) end
		v = r
	else
		local w = want[t]
		if w then
			if w == "number" and rtype(v) == "string" and tonumber(v) then v = tonumber(v) end
			if w == "string" and rtype(v) == "number" then v = tostring(v) end
			if w == "string" and typeof(v) == "Content" then v = v.Uri or "" end
			if typeof(v) ~= w then rerror(fmt("Unable to assign property %s. %s expected, got %s", k, w, v == nil and "nil" or typeof(v)), 2) end
			if t == "Float32" then v = fr(v) elseif t == "Int32" or t == "Int64" then v = math.modf(v) end
		end
	end
	if k == "Color" and d.props.BrickColor then d.props.BrickColor = env.BrickColor.new(v) end
	if k == "BrickColor" and d.props.Color ~= nil then d.props.Color = v.Color end
	if isa(d.ClassName, "BasePart") then
		if k == "Position" then local q = data[d.props.CFrame] d.props.CFrame = cfn{v.X, v.Y, v.Z, table.unpack(q, 4, 12)}
		elseif k == "CFrame" then d.props.Position = v.Position local x, y, z = cfm.ToEulerAnglesYXZ(v) d.props.Orientation = V3(math.deg(x), math.deg(y), math.deg(z)) d.props.Rotation = d.props.Orientation
		elseif k == "Orientation" or k == "Rotation" then local q = data[d.props.CFrame] local r = data[euly(math.rad(v.X), math.rad(v.Y), math.rad(v.Z))] d.props.CFrame = cfn{q[1], q[2], q[3], table.unpack(r, 4, 12)}
		elseif k == "Size" then v = V3(math.clamp(v.X, 0.001, 2048), math.clamp(v.Y, 0.001, 2048), math.clamp(v.Z, 0.001, 2048)) end
	end
	local old = d.props[k]
	if k == "Text" and d.props.TextFits ~= nil then d.props.ContentText = v end
	if k == "Transparency" then d.props.LocalTransparencyModifier = d.props.LocalTransparencyModifier end
	d.props[k] = v
	if __H.onset then __H.onset(s, k, v) end
	if old ~= v then changed(s, k, v) end
end
imt.__tostring = function(s) return data[s].props.Name end
imt.__metatable = "The metatable is locked"
local uid = 0
mkinst = function(c, name)
	local o = setmetatable({}, imt)
	local d = { ClassName = c, props = {}, children = {}, sigs = {}, attrs = {}, tags = {}, isval = string.sub(c, -5) == "Value" }
	uid = uid + 1
	d.uid = uid
	local q = cls(c)
	if q and q[3] then for k, v in pairs(q[6] or {}) do d.props[k] = mkval(v) end end
	d.props.Name = name or c
	if d.props.Archivable == nil then d.props.Archivable = true end
	if q and isa(c, "BasePart") then
		d.props.CFrame = d.props.CFrame or CF.new()
		d.props.Position, d.props.Orientation, d.props.Rotation = V3(), V3(), V3()
		d.props.AssemblyLinearVelocity, d.props.AssemblyAngularVelocity = V3(), V3()
		d.props.BrickColor = brick(194)
	end
	data[o] = d
	return tag(o, "Instance")
end
__RAPI.classes.Instance = __RAPI.classes.Instance or {nil, 0, {}, {}, {}, {}}
for n, d in pairs(__RAPI.classes) do
	local defs, meths, evs = d[4], d[5], d[6]
	d[4], d[5], d[6] = meths, evs, defs
end
__RAPI.classes.Instance[3].Name = "String"
__RAPI.classes.Instance[3].Archivable = "Bool"
__H.mkinst = mkinst
__H.data = data
__H.isa = isa
local function find(s, f, rc) for _, c in ipairs(data[s].children) do if f(c) then return c end if rc then local r = find(c, f, true) if r then return r end end end end
local function sarg(v, i, f) if rtype(v) == "number" then return tostring(v) end if rtype(v) ~= "string" then if v == nil then rerror("Argument " .. i .. " missing or nil", 3) end rerror(fmt("invalid argument #%d to '%s' (string expected, got %s)", i, f, typeof(v)), 3) end return v end
local function clone(s, map)
	local d = data[s]
	if not d.props.Archivable then return nil end
	local n = mkinst(d.ClassName)
	map[s] = n
	local e = data[n]
	e.props, e.attrs, e.tags = table.clone(d.props), table.clone(d.attrs), table.clone(d.tags)
	for _, c in ipairs(d.children) do local x = clone(c, map) if x then data[x].Parent = n table.insert(e.children, x) end end
	return n
end
im.Destroy = function(s) local d = data[s] for _, c in ipairs(table.clone(d.children)) do im.Destroy(c) end if d.sigs.Destroying then fire(d.sigs.Destroying) end if not d.locked then setparent(s, nil) end d.locked = true for _, q in pairs(d.sigs) do for _, c in ipairs(data[q].list) do data[c].Connected = false end end end
im.destroy, im.Remove, im.remove = im.Destroy, function(s) setparent(s, nil) end, function(s) setparent(s, nil) end
im.ClearAllChildren = function(s) for _, c in ipairs(table.clone(data[s].children)) do im.Destroy(c) end end
im.Clone = function(s) local m = {} local r = clone(s, m) for _, n in pairs(m) do for k, v in pairs(data[n].props) do if m[v] then data[n].props[k] = m[v] end end end return r end
im.clone = im.Clone
im.IsA = function(s, c) return isa(data[s].ClassName, c) end
im.isA = im.IsA
im.GetChildren = function(s) return table.clone(data[s].children) end
im.getChildren, im.children = im.GetChildren, im.GetChildren
im.GetDescendants = function(s) local r = {} local function w(x) for _, c in ipairs(data[x].children) do r[#r+1] = c w(c) end end w(s) return r end
im.FindFirstChild = function(s, n, rc) n = sarg(n, 1, "FindFirstChild") return find(s, function(c) return data[c].props.Name == n end, rc) end
im.findFirstChild = im.FindFirstChild
im.FindFirstChildOfClass = function(s, n) n = sarg(n, 1, "FindFirstChildOfClass") return find(s, function(c) return data[c].ClassName == n end) end
im.FindFirstChildWhichIsA = function(s, n, rc) n = sarg(n, 1, "FindFirstChildWhichIsA") return find(s, function(c) return isa(data[c].ClassName, n) end, rc) end
im.FindFirstDescendant = function(s, n) return find(s, function(c) return data[c].props.Name == n end, true) end
local function anc(s, f) local p = data[s].Parent while p do if f(p) then return p end p = data[p].Parent end end
im.FindFirstAncestor = function(s, n) return anc(s, function(c) return data[c].props.Name == n end) end
im.FindFirstAncestorOfClass = function(s, n) return anc(s, function(c) return data[c].ClassName == n end) end
im.FindFirstAncestorWhichIsA = function(s, n) return anc(s, function(c) return isa(data[c].ClassName, n) end) end
im.IsDescendantOf = function(s, a) if a == nil then return data[s].Parent == nil end return anc(s, function(c) return c == a end) ~= nil end
im.IsAncestorOf = function(s, d) return anc(d, function(c) return c == s end) ~= nil end
im.isDescendantOf = im.IsDescendantOf
im.WaitForChild = function(s, n, t) n = sarg(n, 1, "WaitForChild") local r = im.FindFirstChild(s, n) if r then return r end if __H.onwait then return __H.onwait(s, n, t) end return nil end
im.GetFullName = function(s) local r = data[s].props.Name local p = data[s].Parent while p and data[p].ClassName ~= "DataModel" do r = data[p].props.Name .. "." .. r p = data[p].Parent end return r end
im.GetDebugId = function(s) return "0_" .. data[s].uid end
im.GetPropertyChangedSignal = function(s, k)
	local d = data[s]
	if k ~= "Parent" and k ~= "ClassName" and not findin(d.ClassName, 3, k) then rerror(tostring(k) .. " is not a valid property name.", 2) end
	d.psig = d.psig or {}
	if not d.psig[k] then d.psig[k] = signal("PropertyChangedSignal") end
	return d.psig[k]
end
local okattr = {["string"]=1,boolean=1,number=1,UDim=1,UDim2=1,BrickColor=1,Color3=1,Vector2=1,Vector3=1,CFrame=1,NumberSequence=1,ColorSequence=1,NumberRange=1,Rect=1,Font=1,EnumItem=1}
im.SetAttribute = function(s, k, v)
	if rtype(k) ~= "string" then rerror("Argument 1 missing or nil", 2) end
	if string.find(k, "[^%w_%-%./]") then rerror("Attribute name contains invalid characters", 2) end
	if string.sub(k, 1, 3) == "RBX" then rerror("Attribute name must not start with \"RBX\"", 2) end
	if v ~= nil and not okattr[typeof(v)] then rerror(typeof(v) .. " is not a supported attribute type", 2) end
	local d = data[s]
	if d.attrs[k] == v then return end
	d.attrs[k] = v
	if d.asig and d.asig[k] then fire(d.asig[k]) end
	if d.sigs.AttributeChanged then fire(d.sigs.AttributeChanged, k) end
end
im.GetAttribute = function(s, k) return data[s].attrs[k] end
im.GetAttributes = function(s) return table.clone(data[s].attrs) end
im.GetAttributeChangedSignal = function(s, k) local d = data[s] d.asig = d.asig or {} if not d.asig[k] then d.asig[k] = signal("AttributeChangedSignal") end return d.asig[k] end
im.AddTag = function(s, t) if not table.find(data[s].tags, t) then table.insert(data[s].tags, t) end end
im.RemoveTag = function(s, t) local i = table.find(data[s].tags, t) if i then table.remove(data[s].tags, i) end end
im.HasTag = function(s, t) return table.find(data[s].tags, t) ~= nil end
im.GetTags = function(s) return table.clone(data[s].tags) end
local function defval(s, k)
	local d = data[s]
	local t = k ~= "Parent" and k ~= "ClassName" and findin(d.ClassName, 3, k)
	if not t then rerror(tostring(k) .. " is not a valid property name.", 3) end
	if k == "Name" then return d.ClassName end
	d.defs = d.defs or data[mkinst(d.ClassName)].props
	local v = d.defs[k]
	if v == nil then v = deftype((string.gsub(t, "!$", ""))) end
	return v
end
im.IsPropertyModified = function(s, k)
	local v = defval(s, k)
	local c = data[s].props[k]
	if c == nil then return false end
	return c ~= v
end
im.ResetPropertyToDefault = function(s, k) local v = defval(s, k) if v ~= nil then s[k] = v else data[s].props[k] = nil end end
local function selparse(str)
	local p = 1
	local list
	local function ws() p = string.match(str, "^%s*()", p) end
	local function bad() rerror("Invalid selector: " .. str, 0) end
	local function ident() local a, e = string.match(str, "^([%w_%-]+)()", p) if not a then bad() end p = e return a end
	local function value()
		ws()
		local c = string.sub(str, p, p)
		if c == '"' or c == "'" then
			local r = {}
			p = p + 1
			while true do
				local x = string.sub(str, p, p)
				if x == "" then bad() elseif x == c then p = p + 1 return {table.concat(r), true} elseif x == "\\" then r[#r+1] = string.sub(str, p + 1, p + 1) p = p + 2 else r[#r+1] = x p = p + 1 end
			end
		end
		local depth, a = 0, p
		while p <= #str do
			local x = string.sub(str, p, p)
			if x == "(" then depth = depth + 1 elseif x == ")" then depth = depth - 1 elseif x == "]" and depth <= 0 then break end
			p = p + 1
		end
		return {string.match(string.sub(str, a, p - 1), "^%s*(.-)%s*$"), false}
	end
	local function compound()
		local t = {}
		ws()
		if string.match(str, "^[%a_*]", p) then
			if string.sub(str, p, p) == "*" then p = p + 1 else t[#t+1] = {"class", ident()} end
		end
		while true do
			ws()
			local c = string.sub(str, p, p)
			if c == "." then p = p + 1 t[#t+1] = {"tag", ident()}
			elseif c == "#" then p = p + 1 t[#t+1] = {"name", ident()}
			elseif c == "[" then
				p = p + 1 ws()
				local at = string.sub(str, p, p) == "$"
				if at then p = p + 1 end
				local n = ident()
				ws()
				if string.sub(str, p, p) == "=" then p = p + 1 local v = value() t[#t+1] = {at and "attr" or "prop", n, v} else t[#t+1] = {at and "hasattr" or "hasprop", n} end
				ws()
				if string.sub(str, p, p) ~= "]" then bad() end
				p = p + 1
			elseif c == ":" then
				p = p + 1
				if string.sub(str, p, p) == ":" then bad() end
				local n = ident()
				ws()
				if (n ~= "not" and n ~= "has") or string.sub(str, p, p) ~= "(" then bad() end
				p = p + 1
				t[#t+1] = {n, list(true)}
				ws()
				if string.sub(str, p, p) ~= ")" then bad() end
				p = p + 1
			else break end
		end
		return t
	end
	list = function(inner)
		local r = {}
		while true do
			local sel = {}
			ws()
			local comb
			if string.sub(str, p, p + 1) == ">>" then comb = ">>" p = p + 2 elseif string.sub(str, p, p) == ">" then comb = ">" p = p + 1 end
			while true do
				local c = compound()
				if #c == 0 and string.sub(str, p - 1, p - 1) ~= "*" then bad() end
				sel[#sel+1] = {comb, c}
				ws()
				if string.sub(str, p, p + 1) == ">>" then comb = ">>" p = p + 2 elseif string.sub(str, p, p) == ">" then comb = ">" p = p + 1 else break end
			end
			r[#r+1] = sel
			ws()
			if string.sub(str, p, p) == "," then p = p + 1 else break end
		end
		return r
	end
	local r = list(false)
	ws()
	if p <= #str then bad() end
	return r
end
local selmatch
local function veq(v, w)
	if v == nil then return w[1] == "nil" and not w[2] end
	local t = typeof(v)
	if t == "string" then return v == w[1] end
	if w[2] then return t == "EnumItem" and v.Name == w[1] end
	if t == "boolean" then return tostring(v) == w[1] end
	if t == "number" then local n = tonumber(w[1]) return n ~= nil and (n == v or fr(n) == v) end
	if t == "EnumItem" then return tostring(v) == w[1] or v.Name == w[1] end
	local n = {}
	for x in string.gmatch(w[1], "%-?[%d%.]+[eE]?%-?%d*") do n[#n+1] = tonumber(x) end
	local a = {}
	for x in string.gmatch(tostring(v), "%-?[%d%.]+[eE]?%-?%d*") do a[#a+1] = tonumber(x) end
	if t == "Color3" and string.find(w[1], "fromRGB") then for i = 1, #a do a[i] = math.round(a[i] * 255) end end
	if string.match(w[1], "^%a+3") or string.match(w[1], "^%a+2") then table.remove(n, 1) end
	if #n ~= #a then return false end
	for i = 1, #n do if abs(n[i] - a[i]) > 1e-4 then return false end end
	return true
end
local function selone(i, c, scope)
	local d = data[i]
	for _, q in ipairs(c) do
		local k = q[1]
		local ok
		if k == "class" then ok = isa(d.ClassName, q[2])
		elseif k == "tag" then ok = table.find(d.tags, q[2]) ~= nil
		elseif k == "name" then ok = d.props.Name == q[2]
		elseif k == "attr" then ok = d.attrs[q[2]] ~= nil and veq(d.attrs[q[2]], q[3])
		elseif k == "hasattr" then ok = d.attrs[q[2]] ~= nil
		elseif k == "prop" or k == "hasprop" then
			ok = findin(d.ClassName, 3, q[2]) ~= nil
			if ok and k == "prop" then ok = veq((member(i, d, q[2])), q[3]) end
		elseif k == "not" then
			ok = true
			for _, sel in ipairs(q[2]) do if selmatch(i, sel, #sel, scope) then ok = false end end
		elseif k == "has" then
			ok = false
			for _, sel in ipairs(q[2]) do
				if not ok then for _, x in ipairs(im.GetDescendants(i)) do if selmatch(x, sel, #sel, i) then ok = true break end end end
			end
		end
		if not ok then return false end
	end
	return true
end
selmatch = function(i, sel, n, scope)
	if not selone(i, sel[n][2], scope) then return false end
	local comb = sel[n][1]
	if n == 1 then
		if comb == ">" then return data[i].Parent == scope end
		return true
	end
	local p = data[i].Parent
	if comb == ">" then return p ~= nil and p ~= scope and selmatch(p, sel, n - 1, scope) end
	while p and p ~= scope do if selmatch(p, sel, n - 1, scope) then return true end p = data[p].Parent end
	return false
end
im.QueryDescendants = function(s, q)
	q = sarg(q, 1, "QueryDescendants")
	local ok, l = rpcall(selparse, q)
	if not ok then rerror(l, 3) end
	local r = {}
	for _, i in ipairs(im.GetDescendants(s)) do for _, sel in ipairs(l) do if selmatch(i, sel, #sel, s) then r[#r+1] = i break end end end
	return r
end
im.GetActor = function() return nil end
local M = {}
__H.methods = M
local services = {}
local legacy = { ["Run Service"] = "RunService" }
local function getsvc(n)
	n = legacy[n] or n
	if services[n] then return services[n] end
	local c = cls(n)
	if not c or bit32.band(c[2], 2) == 0 then return nil end
	local nice = { RunService = "Run Service", Stats = "Stats" }
	local s = mkinst(n, nice[n])
	services[n] = s
	data[s].Parent = env.game
	table.insert(data[env.game].children, s)
	data[s].locked = true
	if __H.svcinit[n] then __H.svcinit[n](s, data[s]) end
	return s
end
__H.getsvc = getsvc
__H.svcinit = {}
M.ServiceProvider = {
	GetService = function(s, n) n = sarg(n, 1, "GetService") local r = getsvc(n) if not r then rerror("'" .. tostring(n) .. "' is not a valid Service name", 3) end return r end,
	FindService = function(s, n) n = sarg(n, 1, "FindService") local r = getsvc(n) if not r then rerror("'" .. tostring(n) .. "' is not a valid Service name", 3) end return r end }
M.ServiceProvider.getService, M.ServiceProvider.service = M.ServiceProvider.GetService, M.ServiceProvider.GetService
local game = mkinst("DataModel", "Game")
env.game, env.Game = game, game
data[game].props.PlaceId, data[game].props.GameId, data[game].props.JobId, data[game].props.CreatorId, data[game].props.PlaceVersion = 2753915549, 994732206, "8f14e45f-ceea-467f-a0e6-7b1a1a1a1a1a", 4372130, 100
data[game].locked = true
M.DataModel = { IsLoaded = function() return true end, BindToClose = function() end,
	HttpGet = function(s, u) if __H.onhttp then return __H.onhttp(u) end return "" end, GetObjects = function() return {} end }
M.DataModel.HttpGetAsync = M.DataModel.HttpGet
M.RunService = { IsStudio = function() return false end, IsClient = function() return true end, IsServer = function() return false end, IsRunning = function() return true end, IsRunMode = function() return false end, IsEdit = function() return false end,
	BindToRenderStep = function(s, n, p, f) if __H.onbind then __H.onbind(n, p, f) end end, UnbindFromRenderStep = function() end }
M.HttpService = {
	JSONEncode = function(s, v)
		local function j(x)
			local t = rtype(x)
			if x == nil then return "null" elseif t == "boolean" then return tostring(x) elseif t == "number" then if x ~= x or x == huge or x == -huge then return "null" end if x == floor(x) and abs(x) < 1e15 then return fmt("%d", x) end return (string.gsub(fmt("%.17g", x), "^%-?[%d%.e%-%+]+$", function(q) local r = tostring(x) return tonumber(r) == x and r or q end))
			elseif t == "string" then return '"' .. string.gsub(x, '[%c"\\]', function(c) local m = ({['"']='\\"',["\\"]="\\\\",["\n"]="\\n",["\r"]="\\r",["\t"]="\\t"})[c] return m or fmt("\\u%04x", string.byte(c)) end) .. '"'
			elseif t == "table" and not rawT[x] then
				if #x > 0 or next(x) == nil then local r = {} for i, y in ipairs(x) do r[i] = j(y) end return "[" .. table.concat(r, ",") .. "]" end
				local r = {} for k, y in pairs(x) do r[#r+1] = j(tostring(k)) .. ":" .. j(y) end return "{" .. table.concat(r, ",") .. "}" end
			return "null"
		end
		return j(v) end,
	JSONDecode = function(s, str)
		local p = 1
		local function ws() p = string.match(str, "^%s*()", p) end
		local val
		local function bad() rerror("Can't parse JSON", 0) end
		local function st()
			local r = {}
			p = p + 1
			while true do
				local c = string.sub(str, p, p)
				if c == "" then bad() elseif c == '"' then p = p + 1 return table.concat(r)
				elseif c == "\\" then local e = string.sub(str, p+1, p+1) if e == "u" then r[#r+1] = utf8.char(tonumber(string.sub(str, p+2, p+5), 16) or 63) p = p + 6 else r[#r+1] = ({n="\n",t="\t",r="\r",b="\b",f="\f"})[e] or e p = p + 2 end
				else r[#r+1] = c p = p + 1 end
			end
		end
		val = function()
			ws()
			local c = string.sub(str, p, p)
			if c == "{" then local r = {} p = p + 1 ws() if string.sub(str,p,p) == "}" then p = p + 1 return r end
				while true do ws() if string.sub(str,p,p) ~= '"' then bad() end local k = st() ws() if string.sub(str,p,p) ~= ":" then bad() end p = p + 1 r[k] = val() ws() local x = string.sub(str,p,p) p = p + 1 if x == "}" then return r elseif x ~= "," then bad() end end
			elseif c == "[" then local r, n = {}, 0 p = p + 1 ws() if string.sub(str,p,p) == "]" then p = p + 1 return r end
				while true do n = n + 1 r[n] = val() ws() local x = string.sub(str,p,p) p = p + 1 if x == "]" then return r elseif x ~= "," then bad() end end
			elseif c == '"' then return st()
			elseif string.sub(str, p, p+3) == "true" then p = p + 4 return true elseif string.sub(str, p, p+4) == "false" then p = p + 5 return false elseif string.sub(str, p, p+3) == "null" then p = p + 4 return nil end
			local n, e = string.match(str, "^(%-?%d+%.?%d*[eE]?[%+%-]?%d*)()", p)
			if not n then bad() end
			p = e
			return tonumber(n)
		end
		local r = val()
		ws()
		if p <= #str then bad() end
		return r end,
	GenerateGUID = function(s, w) local g = "3F2504E0-4F89-41D3-9A0C-0305E82C3301" g = string.gsub(g, "%x", function(c) return fmt("%X", math.random(0, 15)) end) return w == false and g or "{" .. g .. "}" end,
	UrlEncode = function(s, x) return (string.gsub(x, "[^%w%-_%.~]", function(c) return fmt("%%%02X", string.byte(c)) end)) end }
M.TweenService = { Create = function(s, i, info, goal) chk(info, "TweenInfo", 2, "Create") for k in pairs(goal) do if not findin(data[i].ClassName, 3, k) then rerror("TweenService:Create no property named '" .. tostring(k) .. "' for object '" .. data[i].props.Name .. "'", 3) end end local t = mkinst("Tween") data[t].props.Instance, data[t].props.TweenInfo = i, info data[t].goal = goal return t end,
	SmoothDamp = function(s, cur, tgt, vel, st, mx, dt)
		local function one(c, t, v)
			local sm = math.max(0.0001, st)
			local om = 2 / sm
			local d = dt or 1/60
			local x = om * d
			local ex = 1 / (1 + x + 0.48 * x * x + 0.235 * x * x * x)
			local ch, ot = c - t, t
			local mc = (mx or huge) * sm
			if mc < huge then ch = math.clamp(ch, -mc, mc) end
			t = c - ch
			local tm = (v + om * ch) * d
			v = (v - om * tm) * ex
			local o = t + (ch + tm) * ex
			if (ot - c > 0) == (o > ot) then o = ot v = (o - ot) / d end
			return o, v
		end
		local ty = typeof(cur)
		if ty == "number" then local a, b = one(cur, tgt, vel) return fr(a), fr(b) end
		if ty == "Vector2" then local ax, bx = one(cur.X, tgt.X, vel.X) local ay, by = one(cur.Y, tgt.Y, vel.Y) return V2(ax, ay), V2(bx, by) end
		if ty == "Vector3" then local ax, bx = one(cur.X, tgt.X, vel.X) local ay, by = one(cur.Y, tgt.Y, vel.Y) local az, bz = one(cur.Z, tgt.Z, vel.Z) return V3(ax, ay, az), V3(bx, by, bz) end
		return tgt, vel end,
	GetValue = function(s, a, st, dr)
		local n, dn = st.Name, dr.Name
		local pw = {Quad = 2, Cubic = 3, Quart = 4, Quint = 5}
		local function f(x) if n == "Linear" then return x elseif pw[n] then return x ^ pw[n] elseif n == "Sine" then return 1 - math.cos(x * math.pi / 2) elseif n == "Exponential" then return x == 0 and 0 or 2 ^ (10 * (x - 1)) elseif n == "Circular" then return 1 - sqrt(1 - x * x) elseif n == "Back" then return x * x * (2.70158 * x - 1.70158) end
			local y = 1 - x if y < 1/2.75 then return 1 - 7.5625*y*y elseif y < 2/2.75 then y = y - 1.5/2.75 return 1 - (7.5625*y*y+0.75) elseif y < 2.5/2.75 then y = y - 2.25/2.75 return 1 - (7.5625*y*y+0.9375) else y = y - 2.625/2.75 return 1 - (7.5625*y*y+0.984375) end end
		if dn == "In" then return fr(f(a)) elseif dn == "Out" then return fr(1 - f(1 - a)) end
		if a < 0.5 then return fr(f(a * 2) / 2) end
		return fr(1 - f((1 - a) * 2) / 2) end }
M.TweenBase = { Play = function(s) local d = data[s] d.props.PlaybackState = Enum.PlaybackState.Completed for k, v in pairs(d.goal or {}) do rpcall(function() d.props.Instance[k] = v end) end if d.sigs.Completed then fire(d.sigs.Completed, Enum.PlaybackState.Completed) end end, Pause = function() end, Cancel = function() end }
M.CollectionService = { AddTag = function(s, i, t) im.AddTag(i, t) end, RemoveTag = function(s, i, t) im.RemoveTag(i, t) end, HasTag = function(s, i, t) return im.HasTag(i, t) end, GetTags = function(s, i) return im.GetTags(i) end,
	GetTagged = function(s, t) local r = {} for _, i in ipairs(im.GetDescendants(game)) do if im.HasTag(i, t) then r[#r+1] = i end end return r end,
	GetInstanceAddedSignal = function() return signal("InstanceAdded") end, GetInstanceRemovedSignal = function() return signal("InstanceRemoved") end }
M.Debris = { AddItem = function() end }
M.BindableEvent = { Fire = function(s, ...) local g = s.Event fire(g, ...) end }
M.BindableFunction = { Invoke = function(s, ...) local f = data[s].props.OnInvoke if f then return f(...) end end }
M.RemoteEvent = { FireServer = function(s, ...) if __H.onremote then __H.onremote(s, "FireServer", ...) end end }
M.UnreliableRemoteEvent = M.RemoteEvent
M.RemoteFunction = { InvokeServer = function(s, ...) if __H.onremote then __H.onremote(s, "InvokeServer", ...) end end }
local dens = { Plastic = 0.7, SmoothPlastic = 0.7, Neon = 0.7, Wood = 0.35, WoodPlanks = 0.35, Marble = 2.563, Slate = 2.691, Concrete = 2.403, Granite = 2.691, Brick = 1.922, Pebble = 2.403, Cobblestone = 2.691, CorrodedMetal = 7.85, DiamondPlate = 7.85, Foil = 2.7, Metal = 7.85, Grass = 0.9, Sand = 1.602, Fabric = 0.7, Ice = 0.919, Glass = 2.403, ForceField = 2.403, Rock = 2.69, Basalt = 2.691, Glacier = 0.919, Snow = 0.9, Sandstone = 2.691, Mud = 0.9, Ground = 0.9, Asphalt = 2.36, Salt = 2.165, Limestone = 2.691, Pavement = 2.691, LeafyGrass = 0.9, CrackedLava = 2.691 }
local function partmass(s)
	local p = data[s].props
	local z = data[p.Size]
	local c = p.CustomPhysicalProperties
	local rho = c and typeof(c) == "PhysicalProperties" and c.Density or dens[p.Material and p.Material.Name or "Plastic"] or 0.7
	local vol = z[1] * z[2] * z[3]
	local sh = p.Shape and p.Shape.Name
	if sh == "Ball" then local r = math.min(z[1], z[2], z[3]) / 2 vol = 4 / 3 * math.pi * r ^ 3
	elseif sh == "Cylinder" then local r = math.min(z[2], z[3]) / 2 vol = math.pi * r * r * z[1]
	elseif sh == "Wedge" or data[s].ClassName == "WedgePart" then vol = vol / 2 elseif sh == "CornerWedge" or data[s].ClassName == "CornerWedgePart" then vol = vol / 3 end
	return vol * rho
end
local function inworld(s) return env.workspace and im.IsDescendantOf(s, env.workspace) end
local function inertia(s)
	local p = data[s].props
	local z = data[p.Size]
	local m = partmass(s)
	if p.Shape and p.Shape.Name == "Ball" then local r = math.min(z[1], z[2], z[3]) / 2 local i = 0.4 * m * r * r return {i, i, i} end
	return {m / 12 * (z[2]^2 + z[3]^2), m / 12 * (z[1]^2 + z[3]^2), m / 12 * (z[1]^2 + z[2]^2)}
end
local function tolocal(a, v) return {a[4]*v[1]+a[7]*v[2]+a[10]*v[3], a[5]*v[1]+a[8]*v[2]+a[11]*v[3], a[6]*v[1]+a[9]*v[2]+a[12]*v[3]} end
local function toworld(a, v) return {a[4]*v[1]+a[5]*v[2]+a[6]*v[3], a[7]*v[1]+a[8]*v[2]+a[9]*v[3], a[10]*v[1]+a[11]*v[2]+a[12]*v[3]} end
local function gyro(a, i, w)
	local l = tolocal(a, w)
	local iw = toworld(a, {l[1]*i[1], l[2]*i[2], l[3]*i[3]})
	return crs(w, iw)
end
local function fixed(s) return data[s].props.Anchored or not inworld(s) end
M.BasePart = { GetMass = function(s) return fr(partmass(s)) end,
	AngularAccelerationToTorque = function(s, acc, w)
		acc, w = chk(acc, "Vector3", 1, "AngularAccelerationToTorque"), w and chk(w, "Vector3", 2, "AngularAccelerationToTorque") or {0, 0, 0}
		if fixed(s) then return V3(huge, huge, huge) end
		local a, i = data[data[s].props.CFrame], inertia(s)
		local l = tolocal(a, acc)
		local t, g = toworld(a, {l[1]*i[1], l[2]*i[2], l[3]*i[3]}), gyro(a, i, w)
		return V3(t[1]+g[1], t[2]+g[2], t[3]+g[3])
	end,
	TorqueToAngularAcceleration = function(s, tq, w)
		tq, w = chk(tq, "Vector3", 1, "TorqueToAngularAcceleration"), w and chk(w, "Vector3", 2, "TorqueToAngularAcceleration") or {0, 0, 0}
		if fixed(s) then return V3() end
		local a, i = data[data[s].props.CFrame], inertia(s)
		local g = gyro(a, i, w)
		local l = tolocal(a, {tq[1]-g[1], tq[2]-g[2], tq[3]-g[3]})
		local r = toworld(a, {l[1]/i[1], l[2]/i[2], l[3]/i[3]})
		return V3(r[1], r[2], r[3])
	end,
	GetVelocityAtPosition = function(s, p)
		local d = data[s].props
		p = chk(p, "Vector3", 1, "GetVelocityAtPosition")
		local v, w, c = data[d.AssemblyLinearVelocity], data[d.AssemblyAngularVelocity], data[d.CFrame]
		local r = crs(w, {p[1]-c[1], p[2]-c[2], p[3]-c[3]})
		return V3(v[1]+r[1], v[2]+r[2], v[3]+r[3])
	end,
	ApplyImpulse = function(s, j) local d = data[s].props if not fixed(s) then d.AssemblyLinearVelocity = d.AssemblyLinearVelocity + j / partmass(s) end end,
	ApplyAngularImpulse = function() end, ApplyImpulseAtPosition = function() end,
	GetVelocityAtPoint = nil,
	GetNetworkOwner = function() return nil end, IsNetworkOwner = function() return true end, GetTouchingParts = function() return {} end, GetConnectedParts = function(s) return {s} end, GetRootPart = function(s) return s end, IsGrounded = function(s) return data[s].props.Anchored end, CanCollideWith = function() return true end }
M.PVInstance = { GetPivot = function(s) return data[s].props.CFrame or data[s].pivot or CF.new() end, PivotTo = function(s, c) if data[s].props.CFrame then s.CFrame = c else data[s].pivot = c end end }
M.Model = { GetExtentsSize = function(s) return V3() end, GetBoundingBox = function(s) return CF.new(), V3() end, SetPrimaryPartCFrame = function(s, c) end, GetPrimaryPartCFrame = function() return CF.new() end, MoveTo = function() end, TranslateBy = function() end, GetScale = function() return 1 end, ScaleTo = function() end }
local mrr = rec("RaycastResult", nil, nil, nil, function(s) local d = data[s] return "RaycastResult{" .. d.Instance.Name .. " @ " .. tostring(d.Position) .. "}" end)
local function shapeof(p, bounds)
	local d = data[p].props
	local z = data[d.Size]
	local b = not bounds and d.Shape and d.Shape.Name == "Ball"
	local c = data[d.CFrame]
	return { c = {c[1], c[2], c[3]}, a = {{c[4],c[7],c[10]}, {c[5],c[8],c[11]}, {c[6],c[9],c[12]}}, h = {z[1]/2, z[2]/2, z[3]/2}, ball = b and math.min(z[1], z[2], z[3]) / 2 or nil }
end
local function d3(a, b) return a[1]*b[1]+a[2]*b[2]+a[3]*b[3] end
local function s3(a, b) return {a[1]-b[1], a[2]-b[2], a[3]-b[3]} end
local function m3(a, b, t) return {a[1]+b[1]*t, a[2]+b[2]*t, a[3]+b[3]*t} end
local function closest(o, p)
	local r = s3(p, o.c)
	local q = o.c
	for i = 1, 3 do q = m3(q, o.a[i], math.clamp(d3(r, o.a[i]), -o.h[i], o.h[i])) end
	return q
end
M.BasePart.GetClosestPointOnSurface = function(s, p) local q = closest(shapeof(s), chk(p, "Vector3", 1, "GetClosestPointOnSurface")) return V3(q[1], q[2], q[3]) end
local function raybox(o, p, v)
	local t0, t1, n = -huge, huge, nil
	local r = s3(p, o.c)
	for i = 1, 3 do
		local e, f = d3(r, o.a[i]), d3(v, o.a[i])
		if abs(f) < 1e-12 then if abs(e) > o.h[i] then return nil end
		else
			local a, b = (-o.h[i] - e) / f, (o.h[i] - e) / f
			if a > b then a, b = b, a end
			if a > t0 then t0 = a n = m3({0,0,0}, o.a[i], f > 0 and -1 or 1) end
			if b < t1 then t1 = b end
			if t0 > t1 then return nil end
		end
	end
	if t0 < 0 or t0 > 1 then return nil end
	return t0, n
end
local function rayball(c, r, p, v)
	local m = s3(p, c)
	local a, b, q = d3(v, v), d3(m, v), d3(m, m) - r * r
	if q < 0 or a == 0 then return nil end
	local k = b * b - a * q
	if k < 0 then return nil end
	local t = (-b - sqrt(k)) / a
	if t < 0 or t > 1 then return nil end
	return t, norm(s3(m3(p, v, t), c))
end
local function overlap(a, b)
	if a.ball and b.ball then local r = s3(a.c, b.c) return d3(r, r) < (a.ball + b.ball)^2 end
	if b.ball then a, b = b, a end
	if a.ball then local r = s3(closest(b, a.c), a.c) return d3(r, r) < a.ball^2 end
	local r = s3(b.c, a.c)
	local function sep(ax)
		if d3(ax, ax) < 1e-9 then return false end
		local ra, rb = 0, 0
		for i = 1, 3 do ra = ra + a.h[i] * abs(d3(a.a[i], ax)) rb = rb + b.h[i] * abs(d3(b.a[i], ax)) end
		return abs(d3(r, ax)) >= ra + rb - 1e-7
	end
	for i = 1, 3 do if sep(a.a[i]) or sep(b.a[i]) then return false end for j = 1, 3 do if sep(crs(a.a[i], b.a[j])) then return false end end end
	return true
end
local function cast(a, v, b)
	if overlap(a, b) then return nil end
	if a.ball and b.ball then local t, n = rayball(b.c, a.ball + b.ball, a.c, v) if not t then return nil end return t, n, m3(b.c, n, b.ball) end
	if a.ball or b.ball then
		local ball, box, dir, flip = a, b, v, false
		if b.ball then ball, box, dir, flip = b, a, {-v[1], -v[2], -v[3]}, true end
		local len = sqrt(d3(v, v))
		if len == 0 then return nil end
		local t = 0
		for _ = 1, 200 do
			local c = m3(ball.c, dir, t)
			local q = closest(box, c)
			local r = s3(c, q)
			local ds = sqrt(d3(r, r)) - ball.ball
			if ds < 1e-5 then
				local n = norm(r)
				local pt = m3(q, v, flip and t or 0)
				if flip then n = {-n[1], -n[2], -n[3]} end
				return t, n, pt
			end
			t = t + ds / len
			if t > 1 then return nil end
		end
		return nil
	end
	local t0, t1, bn = -huge, huge, nil
	local r = s3(b.c, a.c)
	local function ax(x)
		local l = sqrt(d3(x, x))
		if l < 1e-6 then return true end
		x = {x[1]/l, x[2]/l, x[3]/l}
		local ra = 0
		for i = 1, 3 do ra = ra + a.h[i] * abs(d3(a.a[i], x)) + b.h[i] * abs(d3(b.a[i], x)) end
		local e, f = d3(r, x), d3(v, x)
		if abs(f) < 1e-12 then return abs(e) < ra end
		local p, q = (e - ra) / f, (e + ra) / f
		if p > q then p, q = q, p end
		if p > t0 then t0 = p bn = m3({0,0,0}, x, f > 0 and -1 or 1) end
		if q < t1 then t1 = q end
		return t0 <= t1
	end
	for i = 1, 3 do if not ax(a.a[i]) or not ax(b.a[i]) then return nil end end
	for i = 1, 3 do for j = 1, 3 do if not ax(crs(a.a[i], b.a[j])) then return nil end end end
	if t0 < 0 or t0 > 1 then return nil end
	return t0, bn, closest(b, m3(a.c, v, t0))
end
local function under(i, l) for _, x in ipairs(l) do if i == x or im.IsDescendantOf(i, x) then return true end end return false end
local function candidates(s, q)
	local d = q and data[q] or {}
	local r = {}
	for _, i in ipairs(im.GetDescendants(s)) do
		local p = data[i].props
		if p.CFrame and p.Size and isa(data[i].ClassName, "BasePart") and data[i].ClassName ~= "Terrain" then
			local ok
			if d.RespectCanCollide then ok = p.CanCollide else ok = p.CanQuery ~= false or p.CanCollide end
			if ok and d.IncludeInstances and not under(i, d.IncludeInstances) then ok = false end
			if ok and d.ExcludeInstances and under(i, d.ExcludeInstances) then ok = false end
			if ok and d.FilterDescendantsInstances and not d.IncludeInstances and not d.ExcludeInstances then
				local u = under(i, d.FilterDescendantsInstances)
				if d.FilterType.Name == "Include" then ok = u else ok = not u end
			end
			if ok then r[#r+1] = i end
		end
	end
	return r, d.MaxParts or 0
end
local function result(p, t, n, pt, v) return mrr{Instance = p, Position = V3(pt[1], pt[2], pt[3]), Normal = V3(n[1], n[2], n[3]), Distance = fr(t * sqrt(d3(v, v))), Material = data[p].props.Material or Enum.Material.Plastic} end
local function docast(s, a, v, q, skip)
	local bt, bn, bp, bi
	for _, i in ipairs(candidates(s, q)) do
		if i ~= skip then
			local t, n, pt = cast(a, v, shapeof(i))
			if t and (not bt or t < bt) then bt, bn, bp, bi = t, n, pt, i end
		end
	end
	if not bi then return nil end
	return result(bi, bt, bn, bp, v)
end
local function boxat(c, z) c, z = data[c], data[z] return { c = {c[1], c[2], c[3]}, a = {{c[4],c[7],c[10]}, {c[5],c[8],c[11]}, {c[6],c[9],c[12]}}, h = {z[1]/2, z[2]/2, z[3]/2} } end
local function query(s, a, q, bounds, skip)
	local r = {}
	local l, mx = candidates(s, q)
	for _, i in ipairs(l) do if i ~= skip and overlap(a, shapeof(i, bounds)) then r[#r+1] = i if mx > 0 and #r >= mx then break end end end
	return r
end
M.WorldRoot = {
	Raycast = function(s, o, v, q)
		o, v = chk(o, "Vector3", 1, "Raycast"), chk(v, "Vector3", 2, "Raycast")
		if q ~= nil then chk(q, "RaycastParams", 3, "Raycast") end
		local bt, bn, bi
		for _, i in ipairs(candidates(s, q)) do
			local b = shapeof(i)
			local t, n
			if b.ball then t, n = rayball(b.c, b.ball, o, v) else t, n = raybox(b, o, v) end
			if t and (not bt or t < bt) then bt, bn, bi = t, n, i end
		end
		if not bi then return nil end
		return result(bi, bt, bn, m3(o, v, bt), v)
	end,
	Blockcast = function(s, c, z, v, q) chk(c, "CFrame", 1, "Blockcast") chk(z, "Vector3", 2, "Blockcast") return docast(s, boxat(c, z), chk(v, "Vector3", 3, "Blockcast"), q) end,
	Spherecast = function(s, p, r, v, q) p = chk(p, "Vector3", 1, "Spherecast") return docast(s, { c = p, ball = r }, chk(v, "Vector3", 3, "Spherecast"), q) end,
	Shapecast = function(s, p, v, q) chk(p, "Instance", 1, "Shapecast") return docast(s, shapeof(p), chk(v, "Vector3", 2, "Shapecast"), q, p) end,
	GetPartsInPart = function(s, p, q) chk(p, "Instance", 1, "GetPartsInPart") return query(s, shapeof(p), q, false, p) end,
	GetPartBoundsInBox = function(s, c, z, q) chk(c, "CFrame", 1, "GetPartBoundsInBox") chk(z, "Vector3", 2, "GetPartBoundsInBox") return query(s, boxat(c, z), q, true) end,
	GetPartBoundsInRadius = function(s, p, r, q) return query(s, { c = chk(p, "Vector3", 1, "GetPartBoundsInRadius"), ball = r }, q, true) end,
	FindPartOnRay = function(s, r) return nil, r.Origin + r.Direction, V3(), Enum.Material.Air end,
	BulkMoveTo = function(s, l, c) for i, p in ipairs(l) do p.CFrame = c[i] end end }
M.WorldRoot.FindPartOnRayWithIgnoreList, M.WorldRoot.FindPartOnRayWithWhitelist = M.WorldRoot.FindPartOnRay, M.WorldRoot.FindPartOnRay
M.Workspace = { GetServerTimeNow = function() return os.time() end, GetRealPhysicsFPS = function() return 60 end }
M.Humanoid = { TakeDamage = function(s, n) s.Health = data[s].props.Health - n end, GetState = function() return Enum.HumanoidStateType.Running end, GetPlayingAnimationTracks = function() return {} end, GetAccessories = function() return {} end, GetStateEnabled = function() return true end, LoadAnimation = function() return mkinst("AnimationTrack") end }
M.Animator = { LoadAnimation = function() return mkinst("AnimationTrack") end, GetPlayingAnimationTracks = function() return {} end }
M.Players = { GetPlayers = function(s) local r = {} for _, c in ipairs(data[s].children) do if data[c].ClassName == "Player" then r[#r+1] = c end end return r end, GetPlayerFromCharacter = function(s, c) for _, p in ipairs(data[s].children) do if data[p].props.Character == c then return p end end end, GetPlayerByUserId = function(s, i) for _, p in ipairs(data[s].children) do if data[p].props.UserId == i then return p end end end, GetNameFromUserIdAsync = function() return "Player1" end, GetUserIdFromNameAsync = function() return 1 end, GetUserThumbnailAsync = function(s, i) return "rbxthumb://type=AvatarHeadShot&id=" .. i .. "&w=420&h=420", true end }
M.Players.getPlayers, M.Players.players = M.Players.GetPlayers, M.Players.GetPlayers
M.Player = { GetMouse = function(s) local d = data[s] d.mouse = d.mouse or mkinst("PlayerMouse", "Instance") return d.mouse end, IsFriendsWith = function() return false end, GetRankInGroup = function() return 0 end, IsInGroup = function() return false end, GetNetworkPing = function() return 0.05 end, HasAppearanceLoaded = function() return true end }
M.UserInputService = { GetMouseLocation = function() return V2(400, 300) end, IsKeyDown = function() return false end, IsMouseButtonPressed = function() return false end, GetKeysPressed = function() return {} end, GetLastInputType = function() return Enum.UserInputType.MouseMovement end, GetFocusedTextBox = function() return nil end, GetStringForKeyCode = function(s, k) return string.sub(k.Name, 1, 1) end }
M.GuiService = { GetGuiInset = function() return V2(0, 36), V2(0, 0) end, IsTenFootInterface = function() return false end }
M.TextService = { GetTextSize = function(s, t, z) return V2(#t * z * 0.5, z) end }
M.MarketplaceService = { GetProductInfo = function() return {Name = "Place", Description = "", Creator = {Name = "Roblox", Id = 1}} end, UserOwnsGamePassAsync = function() return false end }
M.Camera = { WorldToViewportPoint = function(s, p) return V3(p.X, p.Y, 1), true end, WorldToScreenPoint = function(s, p) return V3(p.X, p.Y, 1), true end, ViewportPointToRay = function() return env.Ray.new(V3(), V3(0,0,-1)) end, ScreenPointToRay = function() return env.Ray.new(V3(), V3(0,0,-1)) end }
M.Terrain = {
	ReadVoxels = function(s, r, res)
		if res ~= 4 then rerror("Resolution has to equal 4", 3) end
		local sz = r.Size
		local X, Y, Z = math.round(sz.X / res), math.round(sz.Y / res), math.round(sz.Z / res)
		local function g(v) local t = {} for i = 1, X do t[i] = {} for j = 1, Y do t[i][j] = {} for k = 1, Z do t[i][j][k] = v end end end t.Size = V3(X, Y, Z) return t end
		return g(Enum.Material.Air), g(0)
	end,
	WorldToCell = function(s, p) return V3(floor(p.X / 4), floor(p.Y / 4), floor(p.Z / 4)) end,
	WorldToCellPreferSolid = function(s, p) return V3(floor(p.X / 4), floor(p.Y / 4), floor(p.Z / 4)) end,
	WorldToCellPreferEmpty = function(s, p) return V3(floor(p.X / 4), floor(p.Y / 4), floor(p.Z / 4)) end,
	CellCenterToWorld = function(s, x, y, z) return V3(x * 4 + 2, y * 4 + 2, z * 4 + 2) end,
	CellCornerToWorld = function(s, x, y, z) return V3(x * 4, y * 4, z * 4) end,
	CountCells = function() return 0 end, GetMaterialColor = function() return env.Color3.fromRGB(106, 127, 63) end }
M.PathfindingService = { CreatePath = function() return mkinst("Path") end, FindPathAsync = function() return mkinst("Path") end }
M.Path = { ComputeAsync = function() end, GetWaypoints = function() return {} end }
local function p2(s) local d = data[s] d.cps = d.cps or {} return d.cps end
local function abspt(u) u = data[u] return u[2], u[4] end
local function p2seg(s, t)
	local l = p2(s)
	if #l < 2 then return nil end
	local n = #l - 1
	local k = math.min(floor(t * n), n - 1)
	local p, q = l[k + 1], l[k + 2]
	local ax, ay = abspt(data[p].Position) local bx, by = abspt(data[p].RightTangent) local cx, cy = abspt(data[q].LeftTangent) local dx, dy = abspt(data[q].Position)
	return {ax, ay}, {ax + bx, ay + by}, {dx + cx, dy + cy}, {dx, dy}, t * n - k
end
M.Path2D = { GetControlPoints = function(s) return table.clone(p2(s)) end, SetControlPoints = function(s, l) for i, c in ipairs(l) do chk(c, "Path2DControlPoint", i, "SetControlPoints") end data[s].cps = table.clone(l) end,
	GetControlPoint = function(s, i) return p2(s)[i] end, InsertControlPoint = function(s, i, c) table.insert(p2(s), i, c) end, RemoveControlPoint = function(s, i) table.remove(p2(s), i) end, UpdateControlPoint = function(s, i, c) p2(s)[i] = c end,
	GetMaxControlPoints = function() return 250 end,
	GetPositionOnCurve = function(s, t) local a, b, c, d, u = p2seg(s, t) if not a then return UD2() end local w, x, y, z = (1-u)^3, 3*(1-u)^2*u, 3*(1-u)*u*u, u^3 return env.UDim2.new(0, w*a[1]+x*b[1]+y*c[1]+z*d[1], 0, w*a[2]+x*b[2]+y*c[2]+z*d[2]) end,
	GetTangentOnCurve = function(s, t) local a, b, c, d, u = p2seg(s, t) if not a then return V2(0, 0) end 
		if a[1] == b[1] and a[2] == b[2] and c[1] == d[1] and c[2] == d[2] then return V2(d[1]-a[1], d[2]-a[2]) end
		local x, y, z = 3*(1-u)^2, 6*(1-u)*u, 3*u*u
		return V2(x*(b[1]-a[1]) + y*(c[1]-b[1]) + z*(d[1]-c[1]), x*(b[2]-a[2]) + y*(c[2]-b[2]) + z*(d[2]-c[2])) end,
	GetLength = function(s) local l, t = p2(s), 0 for i = 2, #l do local a, b = abspt(l[i-1].Position) local x, y = abspt(l[i].Position) t = t + sqrt((x-a)^2 + (y-b)^2) end return fr(t) end }
M.LogService = { GetLogHistory = function() return {} end }
M.LocalizationService = { GetCountryRegionForPlayerAsync = function() return "US" end }
M.StarterGui = { SetCore = function(...) if __H.onsetcore then __H.onsetcore(...) end end, GetCore = function() return nil end, SetCoreGuiEnabled = function() end, GetCoreGuiEnabled = function() return true end }
M.TeleportService = { Teleport = function() end }
M.Stats = { GetTotalMemoryUsageMb = function() return 1024 end, GetMemoryUsageMbForTag = function() return 10 end }
M.RbxAnalyticsService = { GetClientId = function() return "7C9E6679-7425-40DE-944B-E07FC1F90AE7" end }
__H.svcinit.Workspace = function(s, d)
	local t = mkinst("Terrain") data[t].Parent = s table.insert(d.children, t) d.props.Terrain = t data[t].locked = true
	local c = mkinst("Camera") data[c].Parent = s table.insert(d.children, c) d.props.CurrentCamera = c data[c].props.ViewportSize = V2(1920, 1080) data[c].props.CFrame = CF.new(0, 20, 20) data[c].props.FieldOfView = 70
	d.props.Gravity = 196.2 d.props.DistributedGameTime = 12.5
end
__H.svcinit.Lighting = function(s, d) d.props.ClockTime = 14 d.props.TimeOfDay = "14:00:00" end
__H.svcinit.Players = function(s, d)
	local function add(p, c, n) local i = mkinst(c, n) data[i].Parent = p table.insert(data[p].children, i) return i end
	local p = add(s, "Player", "Player1")
	local q = data[p].props
	q.UserId, q.DisplayName, q.AccountAge = 1234567, "Player1", 900
	d.props.LocalPlayer = p
	d.props.MaxPlayers = 12
	add(p, "PlayerGui") add(p, "Backpack") add(p, "PlayerScripts") add(p, "StarterGear")
	local ch = add(getsvc("Workspace"), "Model", "Player1")
	q.Character = ch
	local h = add(ch, "Humanoid")
	data[h].props.Health, data[h].props.MaxHealth, data[h].props.WalkSpeed, data[h].props.JumpPower = 100, 100, 16, 50
	add(h, "Animator")
	local r = add(ch, "Part", "HumanoidRootPart")
	data[r].props.Size = V3(2, 2, 1)
	add(ch, "Part", "Head") add(ch, "Part", "Torso")
	data[ch].props.PrimaryPart = r
end
__H.M = M
__H.addplayer = function(n)
	local s = getsvc("Players")
	local function add(p, c, m) local i = mkinst(c, m) data[i].Parent = p table.insert(data[p].children, i) return i end
	local p = add(s, "Player", n)
	data[p].props.UserId, data[p].props.DisplayName = 1000 + #data[s].children, n
	add(p, "PlayerGui") add(p, "Backpack")
	return p
end
data[game].props.Workspace = getsvc("Workspace")
env.workspace = data[game].props.Workspace
env.Workspace = env.workspace
local omember = member
local calc = {
	Mass = function(s) return fr(partmass(s)) end, AssemblyMass = function(s) return data[s].props.Anchored and huge or fr(partmass(s)) end,
	AssemblyRootPart = function(s) return s end, AssemblyCenterOfMass = function(s) return data[s].props.Position end, CenterOfMass = function() return V3() end,
	ExtentsSize = function(s) return data[s].props.Size end, ExtentsCFrame = function(s) return data[s].props.CFrame end, CurrentPhysicalProperties = function(s)
		local p = data[s].props return p.CustomPhysicalProperties or env.PhysicalProperties.new(dens[p.Material.Name] or 0.7, 0.3, 0.5, 1, 1) end }
member = function(o, d, k)
	if calc[k] and d.props.Size and d.props.CFrame and isa(d.ClassName, "BasePart") then return calc[k](o), true end
	local v, kn = omember(o, d, k)
	if v == nil and d == data[game] and rtype(k) == "string" then local s = cls(k) and getsvc(k) if s then return s end end
	return v, kn
end
imt.__index = function(s, k)
	local d = data[s]
	local v, known = member(s, d, k)
	if v == nil and not known and k ~= "Parent" then
		if __H.onindex then local r = __H.onindex(s, k, d.ClassName) if r ~= nil then return r end end
		rerror(tostring(k) .. " is not a valid member of " .. d.ClassName .. " \"" .. im.GetFullName(s) .. "\"", 2)
	end
	return v
end
env.Instance = { new = function(c, p)
	if rtype(c) ~= "string" then rerror(fmt("invalid argument #1 to 'new' (string expected, got %s)", c == nil and "nil" or typeof(c)), 2) end
	local q = cls(c)
	if not q or bit32.band(q[2], 1) == 0 or q[2] == 3 or c == "Instance" then rerror("Unable to create an Instance of type \"" .. tostring(c) .. "\"", 2) end
	if p ~= nil and typeof(p) ~= "Instance" then rerror(fmt("invalid argument #2 to 'new' (Instance expected, got %s)", typeof(p)), 2) end
	local i = mkinst(c)
	if __H.oncreate then __H.oncreate(i, c) end
	if p then i.Parent = p end
	return i
end, fromExisting = function(i) return im.Clone(i) end }
local scr = mkinst("LocalScript", "LocalScript")
data[scr].Parent = nil
env.script = scr
env.print = function(...) if __H.onprint then __H.onprint(...) else rprint(...) end end
env.setmetatable = function(t, m) if rtype(t) == "table" and rawT[t] then rerror("invalid argument #1 to 'setmetatable' (table expected, got userdata)", 2) end return setmetatable(t, m) end
for _, n in ipairs{"next", "pairs", "ipairs", "rawget", "rawset", "rawlen"} do
	local f = getfenv()[n]
	if f then env[n] = function(...) local a = ... if a ~= nil and rawT[a] then rerror(fmt("invalid argument #1 to '%s' (table expected, got %s)", n, typeof(a)), 2) end return f(...) end end
end
local rnext = next
env.next, env.pairs, env.ipairs = nil, nil, nil
return __H
