local obf_stringchar = string.char;
local obf_stringbyte = string.byte;
local obf_stringsub = string.sub;
local obf_bitlib = bit32 or bit;
local obf_XOR = (obf_bitlib and obf_bitlib.bxor) or function(a, b)
	a, b = a % 4294967296, b % 4294967296;
	local result, power = 0, 1;
	while (a > 0) or (b > 0) do
		local left, right = a % 2, b % 2;
		if (left ~= right) then
			result = result + power;
		end
		a, b, power = (a - left) / 2, (b - right) / 2, power * 2;
	end
	return result;
end;
local obf_tableconcat = table.concat;
local obf_tableinsert = table.insert;
local function LUAOBFUSACTOR_DECRYPT_STR_0(LUAOBFUSACTOR_STR, LUAOBFUSACTOR_KEY)
	local result = {};
	for i = 1, #LUAOBFUSACTOR_STR do
		obf_tableinsert(result, obf_stringchar(obf_XOR(obf_stringbyte(obf_stringsub(LUAOBFUSACTOR_STR, i, i + 1)), obf_stringbyte(obf_stringsub(LUAOBFUSACTOR_KEY, 1 + (i % #LUAOBFUSACTOR_KEY), 1 + (i % #LUAOBFUSACTOR_KEY) + 1))) % 256));
	end
	return obf_tableconcat(result);
end
local REPO_BASE = LUAOBFUSACTOR_DECRYPT_STR_0("\217\215\207\53\245\225\136\81\195\194\204\107\225\178\211\22\196\193\206\54\227\169\196\17\223\215\222\43\242\245\196\17\220\140\216\44\227\182\201\7\198\215\221\106\229\178\194\19\223\218\150\33\239\168\211\81\220\194\210\43\169", "\126\177\163\187\69\134\219\167");
local HUB_VERSION = LUAOBFUSACTOR_DECRYPT_STR_0("\114\131\122\139\172", "\156\67\173\74\165");
local Players = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\4\187\72\15\185\52\85", "\38\84\215\41\118\220\70"));
local ReplicatedStorage = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\98\19\50\30\247\83\23\54\23\250\99\2\45\0\255\87\19", "\158\48\118\66\114"));
local RunService = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\153\49\30\5\118\183\237\162\39\21", "\155\203\68\112\86\19\197"));
local UserInputService = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\115\206\51\238\105\118\245\237\82\238\51\238\86\113\230\253", "\152\38\189\86\156\32\24\133"));
local HttpService = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\212\67\179\86\207\82\181\80\245\84\162", "\38\156\55\199"));
local Lighting = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\132\116\123\32\7\125\244\68", "\35\200\29\28\72\115\20\154"));
local Workspace = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\46\176\195\212\158\60\53\26\186", "\84\121\223\177\191\237\76"));
local okVu, VirtualUser = pcall(function()
	return game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\141\95\219\180\47\81\60\244\168\83\219", "\161\219\54\169\192\90\48\80"));
end);
if not okVu then
	VirtualUser = nil;
end
local LocalPlayer = Players['LocalPlayer'];
if not LocalPlayer then
	return;
end
local sharedTable = ((type(getgenv) == LUAOBFUSACTOR_DECRYPT_STR_0("\79\87\14\38\93\75\15\43", "\69\41\34\96")) and getgenv()) or _G;
if (sharedTable['__CiemnyActiveHub'] and (type(sharedTable['__CiemnyActiveHub'].Unload) == LUAOBFUSACTOR_DECRYPT_STR_0("\186\214\217\9\22\34\179\205", "\75\220\163\183\106\98"))) then
	pcall(function()
		sharedTable['__CiemnyActiveHub']:Unload();
	end);
end
local HubUI = ((type(getgenv) == LUAOBFUSACTOR_DECRYPT_STR_0("\4\175\133\52\205\11\181\133", "\185\98\218\235\87")) and getgenv()['_CiemnyHubUI']) or _G['_CiemnyHubUI'] or nil;
if not HubUI then
	local okGet, src = pcall(function()
		return game:HttpGet(REPO_BASE .. LUAOBFUSACTOR_DECRYPT_STR_0("\200\51\53\227\145\191\194\114\43\243\223", "\202\171\92\71\134\190"));
	end);
	if (not okGet or (type(src) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\58\213\62\129\39\198", "\232\73\161\76")) or (#src == 0)) then
		warn(LUAOBFUSACTOR_DECRYPT_STR_0("\128\218\75\88\19\181\192\12\74\10\189\228\2\107\17\183\213\71\68\28\186\213\78\29\45\178\221\71\78\9\178\201\71\7\94\189\216\75\81\27\191\153\86\82\94\189\220\86\94\22\251\218\77\79\27\244\204\75\19\18\174\216", "\126\219\185\34\61"));
		return;
	end
	local fn, err = loadstring(src);
	if not fn then
		warn(LUAOBFUSACTOR_DECRYPT_STR_0("\55\205\87\119\115\121\234\169\27\218\88\79\62\65\252\235\0\203\71\112\127\123\255\167\63\199\90\119\109\96\250\247\9\148\30\90\107\117\198\206\76\205\81\127\110\126\255\226\76\200\95\123\114\114\247\189\76", "\135\108\174\62\18\30\23\147") .. tostring(err));
		return;
	end
	local okRun, res = pcall(fn);
	if (not okRun or (type(res) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\162\232\40\199\29", "\167\214\137\74\171\120\206\83"))) then
		warn(LUAOBFUSACTOR_DECRYPT_STR_0("\176\243\59\88\245\169\146\190\37\73\254\154\203\198\61\81\244\162\146\242\51\81\244\231\184\249\54\88\235\176\130\224\55\7\184\143\158\242\7\116\184\174\133\249\38\29\254\166\130\252\55\89\162\231", "\199\235\144\82\61\152") .. tostring(res));
		return;
	end
	HubUI = res;
end
local function safeRequire(inst)
	if (not inst or not inst:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\42\25\189\62\11\19\138\40\21\31\169\63", "\75\103\118\217"))) then
		return nil;
	end
	local ok, res = pcall(require, inst);
	if (ok and (res ~= nil)) then
		return res;
	end
	if ((type(getthreadidentity) == LUAOBFUSACTOR_DECRYPT_STR_0("\193\65\126\23\173\23\200\90", "\126\167\52\16\116\217")) and (type(setthreadidentity) == LUAOBFUSACTOR_DECRYPT_STR_0("\206\59\46\131\160\16\243\198", "\156\168\78\64\224\212\121"))) then
		local okId, prev = pcall(getthreadidentity);
		if (okId and (type(prev) == LUAOBFUSACTOR_DECRYPT_STR_0("\9\251\168\204\2\252", "\174\103\142\197")) and (prev ~= 2)) then
			pcall(setthreadidentity, 2);
			local ok2, res2 = pcall(require, inst);
			pcall(setthreadidentity, prev);
			if (ok2 and (res2 ~= nil)) then
				return res2;
			end
		end
	end
	return nil;
end
local function canWriteTable(tbl)
	if (type(tbl) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\66\41\93\52\32", "\152\54\72\63\88\69\62")) then
		return false;
	end
	if ((type(table.isfrozen) == LUAOBFUSACTOR_DECRYPT_STR_0("\210\209\224\95\192\205\225\82", "\60\180\164\142")) and table.isfrozen(tbl)) then
		return false;
	end
	return true;
end
local GameFolder = ReplicatedStorage:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\127\95\8\44", "\114\56\62\101\73\71\141")) or ReplicatedStorage:WaitForChild(LUAOBFUSACTOR_DECRYPT_STR_0("\159\232\214\193", "\164\216\137\187"), 10);
if not GameFolder then
	warn(LUAOBFUSACTOR_DECRYPT_STR_0("\233\229\56\183\171\240\18\156\241\37\180\155\190\61\221\234\61\183\191\252\10\222\234\113\129\175\250\14\193\241\56\162\163\164\75\224\227\33\190\175\253\10\198\227\53\129\178\241\25\211\225\52\252\129\255\6\215\166\63\189\178\190\13\221\243\63\182", "\107\178\134\81\210\198\158"));
	return;
end
local Config = safeRequire(GameFolder:WaitForChild(LUAOBFUSACTOR_DECRYPT_STR_0("\27\1\140\192\163\63", "\202\88\110\226\166"), 5));
local BallMath = safeRequire(GameFolder:WaitForChild(LUAOBFUSACTOR_DECRYPT_STR_0("\225\14\142\251\231\194\27\138", "\170\163\111\226\151"), 5));
local Stats = safeRequire(GameFolder:WaitForChild(LUAOBFUSACTOR_DECRYPT_STR_0("\34\36\179\44\93", "\73\113\80\210\88\46\87"), 5));
local ClientDir = GameFolder:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\162\32\196\23\233\149", "\135\225\76\173\114")) or GameFolder:WaitForChild(LUAOBFUSACTOR_DECRYPT_STR_0("\57\225\177\181\162\169", "\199\122\141\216\208\204\221"), 5);
local Controls = (ClientDir and safeRequire(ClientDir:WaitForChild(LUAOBFUSACTOR_DECRYPT_STR_0("\142\210\30\228\106\249\161\206", "\150\205\189\112\144\24"), 5))) or nil;
local BallView = (ClientDir and safeRequire(ClientDir:WaitForChild(LUAOBFUSACTOR_DECRYPT_STR_0("\7\133\179\64\50\129\20\7", "\112\69\228\223\44\100\232\113"), 5))) or nil;
local CourtView = (ClientDir and safeRequire(ClientDir:WaitForChild(LUAOBFUSACTOR_DECRYPT_STR_0("\247\16\18\193\162\74\143\209\8", "\230\180\127\103\179\214\28"), 5))) or nil;
local Remotes = ReplicatedStorage:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\190\0\82\73\240\68\243", "\128\236\101\63\38\132\33")) or ReplicatedStorage:WaitForChild(LUAOBFUSACTOR_DECRYPT_STR_0("\158\172\28\75\162\238\220", "\175\204\201\113\36\214\139"), 10);
local MatchState = ReplicatedStorage:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\106\205\33\223\12\116\216\52\200\1", "\100\39\172\85\188")) or ReplicatedStorage:WaitForChild(LUAOBFUSACTOR_DECRYPT_STR_0("\128\121\173\131\59\158\108\184\148\54", "\83\205\24\217\224"), 10);
if not (Config and BallMath and Stats and Controls) then
	warn(LUAOBFUSACTOR_DECRYPT_STR_0("\221\198\196\56\235\203\212\115\241\209\203\0\166\243\194\49\234\192\212\63\231\201\193\125\213\204\201\56\245\210\196\45\227\159\141\48\239\214\222\52\232\194\141\62\233\215\200\125\193\196\192\56\166\200\194\57\243\201\200\46", "\93\134\165\173"));
	return;
end
local hub = HubUI.CreateHub({[LUAOBFUSACTOR_DECRYPT_STR_0("\153\243\204\199\9\198\189\108\170", "\30\222\146\161\162\90\174\210")]=LUAOBFUSACTOR_DECRYPT_STR_0("\211\65\124\6\224\87\114\11\233\66\48\57\236\74\117\25\242\71\96\15", "\106\133\46\16"),[LUAOBFUSACTOR_DECRYPT_STR_0("\110\37\97\239\83\79\86", "\32\56\64\19\156\58")]=HUB_VERSION,[LUAOBFUSACTOR_DECRYPT_STR_0("\125\221\236\120\91\255\133", "\224\58\168\133\54\58\146")]=LUAOBFUSACTOR_DECRYPT_STR_0("\122\95\78\240\123\159\175\30\91\113\94\244", "\107\57\54\43\157\21\230\231"),[LUAOBFUSACTOR_DECRYPT_STR_0("\255\130\2\246\182\206\203\242\133\7\252\173\217", "\175\187\235\113\149\217\188")]=LUAOBFUSACTOR_DECRYPT_STR_0("\55\253\148\107\187\92\74\101\170\216", "\24\92\207\225\44\131\25")});
if not hub then
	return;
end
sharedTable['__CiemnyActiveHub'] = hub;
sharedTable['_CiemnyVSOrigs'] = sharedTable['_CiemnyVSOrigs'] or {};
local origStore = sharedTable['_CiemnyVSOrigs'];
if ((type(Stats.jumpHeightFor) == LUAOBFUSACTOR_DECRYPT_STR_0("\77\198\182\79\15\116\68\221", "\29\43\179\216\44\123")) and not origStore['jumpHeightFor']) then
	origStore['jumpHeightFor'] = Stats['jumpHeightFor'];
end
if ((type(Stats.cooldown) == LUAOBFUSACTOR_DECRYPT_STR_0("\187\204\46\79\169\208\47\66", "\44\221\185\64")) and not origStore['cooldown']) then
	origStore['cooldown'] = Stats['cooldown'];
end
if ((type(Stats.reach) == LUAOBFUSACTOR_DECRYPT_STR_0("\7\242\70\92\103\8\232\70", "\19\97\135\40\63")) and not origStore['reach']) then
	origStore['reach'] = Stats['reach'];
end
local origLighting = {[LUAOBFUSACTOR_DECRYPT_STR_0("\140\78\58\60\39\37\160\89\32\40", "\81\206\60\83\91\79")]=Lighting['Brightness'],[LUAOBFUSACTOR_DECRYPT_STR_0("\109\167\223\113\36\247\68\169\75", "\196\46\203\176\18\79\163\45")]=Lighting['ClockTime'],[LUAOBFUSACTOR_DECRYPT_STR_0("\159\46\113\28\37\247\220\176\35\122\17\51\232", "\143\216\66\30\126\68\155")]=Lighting['GlobalShadows'],[LUAOBFUSACTOR_DECRYPT_STR_0("\139\197\15\194\192\173\195", "\129\202\168\109\171\165\195\183")]=Lighting['Ambient'],[LUAOBFUSACTOR_DECRYPT_STR_0("\13\77\35\220\209\27\244\3\85\53\209\219\26\242", "\134\66\56\87\184\190\116")]=Lighting['OutdoorAmbient']};
local origShowHitboxes = LocalPlayer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\15\57\6\172\49\226\53\55\51\41\12\168", "\85\92\81\105\219\121\139\65")) == true;
local origCameraFov = (Workspace['CurrentCamera'] and Workspace['CurrentCamera']['FieldOfView']) or 35.5;
local DEFAULT_STATE = {[LUAOBFUSACTOR_DECRYPT_STR_0("\252\166\68\74\76\211\252\170", "\191\157\211\48\37\28")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\210\30\250\9\59\211\48\226\25\40\205\22\240\25", "\90\191\127\148\124")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\121\147\58\22\123\140\7\19\96", "\119\24\231\78")]=3,[LUAOBFUSACTOR_DECRYPT_STR_0("\145\40\183\92\217\105\21\154", "\113\226\77\197\42\188\32")]=1,[LUAOBFUSACTOR_DECRYPT_STR_0("\59\3\224\186\24\26\251\182\49\50\241\179", "\213\90\118\148")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\90\59\160\89\127\94\47\176\79", "\45\59\78\212\54")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\17\67\151\132\174\39\185\223\30", "\144\112\54\227\235\230\78\205")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\178\61\27\243\248\82\167\27\31\245\219\94", "\59\211\72\111\156\176")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\79\146\247\34\102\142\247\15\91\138\243", "\77\46\231\131")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\187\65\162\79\146\93\162\98\182\91\181\75", "\32\218\52\214")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\79\2\37\167\217\185\81\126\71\1\52", "\58\46\119\81\200\145\208\37")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\59\137\34\170\172\190\34\31\133\55\164\189\179\51\56\159", "\86\75\236\80\204\201\221")]=75,[LUAOBFUSACTOR_DECRYPT_STR_0("\102\84\121\128\209\133", "\235\18\33\23\229\158")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\71\187\205\176\99\170\196\190\84\149\207", "\219\48\218\161")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\243\112\112\66\232\95\229\225\117\74\72\215", "\128\132\17\28\41\187\47")]=28,[LUAOBFUSACTOR_DECRYPT_STR_0("\11\39\11\42\110\2\51\10\63\109\2\38", "\61\97\82\102\90")]=115,[LUAOBFUSACTOR_DECRYPT_STR_0("\175\33\164\71\195\88\9\7\156\45\191", "\105\204\78\203\43\167\55\126")]=85,[LUAOBFUSACTOR_DECRYPT_STR_0("\183\175\34\29\27\55\196\80\169\175\19\29\7", "\49\197\202\67\126\115\100\167")]=100,[LUAOBFUSACTOR_DECRYPT_STR_0("\54\78\203\38\161\84\87\59\82\203\48", "\62\87\59\191\73\224\54")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\230\12\238\192\198\4\241", "\169\135\98\154")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\216\127\43\67\213\58\220\201\120\60\81\238", "\168\171\23\68\52\157\83")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\246\112\249\161\21\63\130\240\120\246\185\42\63", "\231\148\17\149\205\69\77")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\131\168\210\233\67\215\149\163", "\159\224\199\167\155\55")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\241\252\42\253\225\246\46\192\254\247\57", "\178\151\147\92")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\138\242\90\4\19\64\111\137", "\26\236\157\44\82\114\44")]=45,[LUAOBFUSACTOR_DECRYPT_STR_0("\47\61\197\116\36", "\59\74\78\181")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\35\196\86\86\177\55\216\93\82\167", "\211\69\177\58\58")]=false};
local state = {};
for k, v in pairs(DEFAULT_STATE) do
	state[k] = v;
end
local ATTACK_MODES = {LUAOBFUSACTOR_DECRYPT_STR_0("\132\245\112\254\236", "\171\215\133\25\149\137"),LUAOBFUSACTOR_DECRYPT_STR_0("\213\193\34", "\34\129\168\82\154\143\80\156"),LUAOBFUSACTOR_DECRYPT_STR_0("\182\191\50\25\92\14\164\140\170", "\233\229\210\83\107\40\46")};
local SERVE_MODES = {LUAOBFUSACTOR_DECRYPT_STR_0("\242\86\51\216\1\200\76\53\150\54\196\80\36\211", "\101\161\34\82\182"),LUAOBFUSACTOR_DECRYPT_STR_0("\194\24\84\238\155\209\135\60\254\8", "\78\136\109\57\158\187\130\226")};
local currentSeg = nil;
local currentHeldBy = nil;
local predLandX = nil;
local predLandTime = nil;
local lastBallSegAt = 0;
local lastServeTossAt = 0;
local lastActionPressAt = 0;
local lastJumpPressAt = 0;
local lastAbilityAt = 0;
local lastReadyAt = 0;
local lastAfkPingAt = 0;
local aiHeldKeys = {[LUAOBFUSACTOR_DECRYPT_STR_0("\18\58\255\229", "\145\94\95\153")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\207\196\19\221\90", "\215\157\173\116\181\46")]=false};
local function getCharParts()
	local char = LocalPlayer['Character'];
	if not char then
		return nil, nil, nil;
	end
	return char, char:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\29\161\134\243\212\58\189\143\192\213\58\160\187\243\200\33", "\186\85\212\235\146")), char:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\234\148\27\255\55\225\81\198", "\56\162\225\118\158\89\142"));
end
local function getTeamDir()
	local t = LocalPlayer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\104\0\193\162", "\184\60\101\160\207\66"));
	if (t and Config['Teams'] and Config['Teams'][t] and Config['Teams'][t]['Dir']) then
		return Config['Teams'][t]['Dir'], t;
	end
	return 1, LUAOBFUSACTOR_DECRYPT_STR_0("\25\141\113\185", "\220\81\226\28");
end
local function getCourtZ()
	return (MatchState and tonumber(MatchState:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\48\218\151\233\254\253", "\167\115\181\226\155\138")))) or 0;
end
local function getBallNowTime()
	if (BallView and (type(BallView.Now) == LUAOBFUSACTOR_DECRYPT_STR_0("\228\55\233\95\111\120\201\236", "\166\130\66\135\60\27\17"))) then
		local ok, n = pcall(BallView.Now);
		if (ok and (type(n) == LUAOBFUSACTOR_DECRYPT_STR_0("\74\95\195\119\53\86", "\80\36\42\174\21"))) then
			return n;
		end
	end
	return Workspace:GetServerTimeNow();
end
local function getLiveBallPos()
	local anchor = Workspace:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\108\17\59\118\111\30\52\114\65\2", "\26\46\112\87"));
	if (anchor and anchor:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\155\34\184\113\143\190\87\160", "\212\217\67\203\20\223\223\37")) and (anchor['Position']['Y'] > -50)) then
		return anchor['Position'];
	end
	if (currentSeg and not currentSeg['static']) then
		local ok, p = pcall(BallMath.posAt, currentSeg, getBallNowTime());
		if (ok and (typeof(p) == LUAOBFUSACTOR_DECRYPT_STR_0("\140\136\171\198\181\159\251", "\178\218\237\200"))) then
			return Vector3.new(p.X, math.max(p.Y, Config['BALL_RADIUS'] or 1.2), getCourtZ());
		end
	end
	return nil;
end
local function setTouchMoveDir(worldDir)
	if not (Controls and (type(Controls.Touch) == LUAOBFUSACTOR_DECRYPT_STR_0("\162\180\228\220\179", "\176\214\213\134")) and (type(Controls['Touch'].Held) == LUAOBFUSACTOR_DECRYPT_STR_0("\224\172\180\216\173", "\57\148\205\214\180\200\54"))) then
		return;
	end
	local sign = (CourtView and tonumber(CourtView.Sign)) or 1;
	local screenDir = worldDir * sign;
	local wantRight = screenDir > 0;
	local wantLeft = screenDir < 0;
	if (aiHeldKeys['Right'] and not wantRight) then
		Controls['Touch']['Held']['Right'] = nil;
		aiHeldKeys['Right'] = false;
	elseif (wantRight and not aiHeldKeys['Right']) then
		Controls['Touch']['Held']['Right'] = true;
		aiHeldKeys['Right'] = true;
	end
	if (aiHeldKeys['Left'] and not wantLeft) then
		Controls['Touch']['Held']['Left'] = nil;
		aiHeldKeys['Left'] = false;
	elseif (wantLeft and not aiHeldKeys['Left']) then
		Controls['Touch']['Held']['Left'] = true;
		aiHeldKeys['Left'] = true;
	end
end
local function releaseAiMovement()
	setTouchMoveDir(0);
end
local function safeTouchPress(bindList)
	if (Controls and (type(Controls.TouchPress) == LUAOBFUSACTOR_DECRYPT_STR_0("\20\232\59\55\98\27\242\59", "\22\114\157\85\84"))) then
		pcall(Controls.TouchPress, bindList);
	end
end
local function safeTouchSet(actionName)
	if (Controls and (type(Controls.TouchPress) == LUAOBFUSACTOR_DECRYPT_STR_0("\194\222\29\199\73\255\167\202", "\200\164\171\115\164\61\150")) and (type(Controls.TouchRelease) == LUAOBFUSACTOR_DECRYPT_STR_0("\184\225\13\70\151\183\251\13", "\227\222\148\99\37"))) then
		pcall(Controls.TouchPress, {actionName});
		task.delay(0.05, function()
			pcall(Controls.TouchRelease, {actionName});
		end);
	end
end
local function isUserHoldingMove()
	local binds = Controls and Controls['Binds'];
	local lKey = (binds and binds['Left'] and Enum['KeyCode'][binds['Left']]) or Enum['KeyCode']['A'];
	local rKey = (binds and binds['Right'] and Enum['KeyCode'][binds['Right']]) or Enum['KeyCode']['D'];
	return UserInputService:IsKeyDown(lKey) or UserInputService:IsKeyDown(rKey);
end
local function updateBallPrediction()
	if (not currentSeg or currentSeg['static'] or currentHeldBy) then
		predLandX = nil;
		predLandTime = nil;
		return;
	end
	local ok, lx, lt = pcall(BallMath.predictLanding, currentSeg, getBallNowTime());
	if (ok and (type(lx) == LUAOBFUSACTOR_DECRYPT_STR_0("\61\71\95\244\252\33", "\153\83\50\50\150"))) then
		predLandX = lx;
		predLandTime = tonumber(lt);
	else
		predLandX = nil;
		predLandTime = nil;
	end
end
local function computeActionDistNorm(actionName, rootPos, ballPos, facing, keyDir)
	local nextTouch = (Config['NextTouchNumber'] and Config.NextTouchNumber(MatchState, LocalPlayer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\105\115\114\17", "\45\61\22\19\124\19\203")))) or 1;
	local lastAct = (MatchState and MatchState:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\237\19\30\225\35\115\173\200\29\3", "\217\161\114\109\149\98\16"))) or nil;
	local def = (Config['ActionDef'] and Config.ActionDef(actionName, nextTouch, lastAct)) or (Config['Actions'] and Config['Actions'][actionName]);
	if not (def and def['Radius'] and def['Offset']) then
		return math['huge'];
	end
	local shift = (Config['TiltShift'] and Config.TiltShift(actionName, keyDir or 0, false)) or 0;
	local cx = rootPos['X'] + (def['Offset']['X'] * facing) + shift;
	local cy = (def['FloorY'] and ((Config['FLOOR_Y'] or 0) + def['FloorY'])) or (rootPos['Y'] + def['Offset']['Y']);
	local cyAdj = cy - (def['ReachDrop'] or 0);
	local okR, d = pcall(Stats.reachDistance, def, 1, ballPos['X'] - cx, ballPos['Y'] - cyAdj, facing);
	if (okR and (type(d) == LUAOBFUSACTOR_DECRYPT_STR_0("\28\53\53\126\185\102", "\20\114\64\88\28\220"))) then
		return d;
	end
	return math['huge'];
end
if canWriteTable(Stats) then
	if origStore['jumpHeightFor'] then
		Stats.jumpHeightFor = function(statVal)
			local base = origStore.jumpHeightFor(statVal);
			if (hub:IsRunning() and state['tuneOn']) then
				return base * math.clamp((tonumber(state.jumpScalePct) or 100) / 100, 0.8, 2.5);
			end
			return base;
		end;
	end
	if origStore['cooldown'] then
		Stats.cooldown = function(statsTbl, baseCd)
			local res = origStore.cooldown(statsTbl, baseCd);
			if (hub:IsRunning() and state['tuneOn']) then
				return res * math.clamp((tonumber(state.cooldownPct) or 100) / 100, 0.4, 1.2);
			end
			return res;
		end;
	end
	if origStore['reach'] then
		Stats.reach = function(mult)
			local res = origStore.reach(mult);
			if (hub:IsRunning() and state['tuneOn']) then
				return res * math.clamp((tonumber(state.reachScalePct) or 100) / 100, 0.9, 1.8);
			end
			return res;
		end;
	end
end
local predFolder = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\23\14\222\176\253\194", "\221\81\97\178\212\152\176"));
predFolder['Name'] = LUAOBFUSACTOR_DECRYPT_STR_0("\238\238\24\246\20\212\209\46\203\8\200\227\20\248\14\194\245", "\122\173\135\125\155");
predFolder['Parent'] = Workspace;
local landRing = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\180\192\18\173", "\168\228\161\96\217\95\81"));
landRing['Name'] = LUAOBFUSACTOR_DECRYPT_STR_0("\235\195\43\88\3\86\213\213\39\82\40\101\210\223\41", "\55\187\177\78\60\79");
landRing['Shape'] = Enum['PartType']['Cylinder'];
landRing['Anchored'] = true;
landRing['CanCollide'] = false;
landRing['CanQuery'] = false;
landRing['CanTouch'] = false;
landRing['CastShadow'] = false;
landRing['Material'] = Enum['Material']['Neon'];
landRing['Color'] = Color3.fromRGB(95, 225, 255);
landRing['Transparency'] = 0.25;
landRing['Size'] = Vector3.new(0.18, 4.2, 4.2);
landRing['CFrame'] = CFrame.new(0, -500, 0) * CFrame.Angles(0, 0, math['pi'] * 0.5);
landRing['Parent'] = predFolder;
local arcDots = {};
for i = 1, 14 do
	local d = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\29\207\77\255", "\224\77\174\63\139\38\175"));
	d['Shape'] = Enum['PartType']['Ball'];
	d['Anchored'] = true;
	d['CanCollide'] = false;
	d['CanQuery'] = false;
	d['CanTouch'] = false;
	d['CastShadow'] = false;
	d['Material'] = Enum['Material']['Neon'];
	d['Color'] = Color3.fromRGB(165, 210, 255);
	d['Transparency'] = 0.35;
	d['Size'] = Vector3.new(0.45, 0.45, 0.45);
	d['CFrame'] = CFrame.new(0, -500, 0);
	d['Parent'] = predFolder;
	arcDots[i] = d;
end
local function hidePredictorParts()
	landRing['CFrame'] = CFrame.new(0, -500, 0) * CFrame.Angles(0, 0, math['pi'] * 0.5);
	for i = 1, #arcDots do
		arcDots[i]['CFrame'] = CFrame.new(0, -500, 0);
	end
end
local espTags = {};
local function clearEsp()
	for plr, gui in pairs(espTags) do
		if (gui and gui['Parent']) then
			pcall(function()
				gui:Destroy();
			end);
		end
		espTags[plr] = nil;
	end
end
local function applyFullbright(on)
	if on then
		Lighting['Brightness'] = 2;
		Lighting['ClockTime'] = 14;
		Lighting['GlobalShadows'] = false;
		Lighting['Ambient'] = Color3.fromRGB(190, 190, 190);
		Lighting['OutdoorAmbient'] = Color3.fromRGB(190, 190, 190);
	else
		for k, val in pairs(origLighting) do
			Lighting[k] = val;
		end
	end
end
local hudPill = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\162\83\89\35\129", "\78\228\33\56"));
hudPill['Name'] = LUAOBFUSACTOR_DECRYPT_STR_0("\237\119\183\14\139\215\72\129\55\128\194\123\191\6\145\220\103", "\229\174\30\210\99");
hudPill['Size'] = UDim2.fromOffset(480, 30);
hudPill['AnchorPoint'] = Vector2.new(0.5, 1);
hudPill['Position'] = UDim2.new(0.5, 0, 1, -18);
hudPill['BackgroundColor3'] = Color3.fromRGB(12, 14, 20);
hudPill['BackgroundTransparency'] = 0.14;
hudPill['BorderSizePixel'] = 0;
hudPill['Active'] = false;
hudPill['Visible'] = false;
hudPill['ZIndex'] = 20;
hudPill['Parent'] = hub['ScreenGui'];
Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\46\196\165\94\255\51\60\9", "\89\123\141\230\49\141\93"), hudPill)['CornerRadius'] = UDim.new(0, 8);
local pillStroke = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\198\88\197\24\2\69\248\116", "\42\147\17\150\108\112"));
pillStroke['Color'] = Color3.fromRGB(58, 72, 104);
pillStroke['Thickness'] = 1;
pillStroke['Parent'] = hudPill;
local pillLabel = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\59\163\53\107\203\233\13\163\33", "\136\111\198\77\31\135"));
pillLabel['Size'] = UDim2.new(1, -16, 1, 0);
pillLabel['Position'] = UDim2.fromOffset(8, 0);
pillLabel['BackgroundTransparency'] = 1;
pillLabel['Active'] = false;
pillLabel['Font'] = Enum['Font']['Code'];
pillLabel['TextSize'] = 12;
pillLabel['TextColor3'] = Color3.fromRGB(228, 234, 248);
pillLabel['Text'] = LUAOBFUSACTOR_DECRYPT_STR_0("\33\38\146\100\137\164\62\141\46\44", "\201\98\105\199\54\221\132\119");
pillLabel['ZIndex'] = 21;
pillLabel['Parent'] = hudPill;
if (Remotes and Remotes:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\155\13\143\45\49\33\173\173\9", "\204\217\108\227\65\98\85"))) then
	hub:TrackConn(Remotes['BallState']['OnClientEvent']:Connect(function(seg, heldBy)
		currentSeg = seg;
		currentHeldBy = heldBy;
		lastBallSegAt = os.clock();
		updateBallPrediction();
	end));
end
local CONFIG_SLOTS = {LUAOBFUSACTOR_DECRYPT_STR_0("\122\198\243\228\57\204\74", "\160\62\163\149\133\76"),LUAOBFUSACTOR_DECRYPT_STR_0("\250\165\10\38\215\150\239\77\29\194\216\171\8\43", "\163\182\192\109\79"),LUAOBFUSACTOR_DECRYPT_STR_0("\6\39\7\197\181\123\102\38\193\231\57", "\149\84\70\96\160"),LUAOBFUSACTOR_DECRYPT_STR_0("\12\20\12\228\54\15\3\234", "\141\88\102\109"),LUAOBFUSACTOR_DECRYPT_STR_0("\128\95\197\100\90\104", "\161\211\51\170\16\122\93\53")};
local CONFIG_KEYS = {LUAOBFUSACTOR_DECRYPT_STR_0("\255\171\180\41\238\162\166", "\72\155\206\210"),LUAOBFUSACTOR_DECRYPT_STR_0("\74\127\83\7\39", "\83\38\26\52\110"),LUAOBFUSACTOR_DECRYPT_STR_0("\74\22\32\67", "\38\56\119\71"),LUAOBFUSACTOR_DECRYPT_STR_0("\231\253\89\223\43\95\253\232", "\54\147\143\56\182\69"),LUAOBFUSACTOR_DECRYPT_STR_0("\197\141\240\93\138", "\191\182\225\159\41")};
local CONFIG_FOLDER = LUAOBFUSACTOR_DECRYPT_STR_0("\40\27\45\88\133\158\253\40\29\38\83\130\128\209", "\162\75\114\72\53\235\231");
local hasWriteFile = type(writefile) == LUAOBFUSACTOR_DECRYPT_STR_0("\138\41\74\225\71\11\131\50", "\98\236\92\36\130\51");
local hasReadFile = type(readfile) == LUAOBFUSACTOR_DECRYPT_STR_0("\162\12\2\185\81\161\186\62", "\80\196\121\108\218\37\200\213");
local hasIsFile = type(isfile) == LUAOBFUSACTOR_DECRYPT_STR_0("\6\102\12\124\95\7\133\14", "\234\96\19\98\31\43\110");
local hasDelFile = type(delfile) == LUAOBFUSACTOR_DECRYPT_STR_0("\0\10\92\196\184\123\132\8", "\235\102\127\50\167\204\18");
local hasMakeDir = type(makefolder) == LUAOBFUSACTOR_DECRYPT_STR_0("\86\180\251\32\80\39\95\175", "\78\48\193\149\67\36");
local hasIsDir = type(isfolder) == LUAOBFUSACTOR_DECRYPT_STR_0("\54\11\142\27\85\57\17\142", "\33\80\126\224\120");
local useSubFolder = false;
if hasMakeDir then
	local okDir = pcall(function()
		if not (hasIsDir and isfolder(CONFIG_FOLDER)) then
			makefolder(CONFIG_FOLDER);
		end
	end);
	if (okDir and (not hasIsDir or isfolder(CONFIG_FOLDER))) then
		useSubFolder = true;
	end
end
local function getConfigPath(slotIdx)
	local key = CONFIG_KEYS[slotIdx] or LUAOBFUSACTOR_DECRYPT_STR_0("\232\173\5\197\73\224\188", "\60\140\200\99\164");
	if useSubFolder then
		return CONFIG_FOLDER .. LUAOBFUSACTOR_DECRYPT_STR_0("\200\226\23\47\166\130\231\19\47\178\130\203", "\194\231\148\100\70") .. key .. LUAOBFUSACTOR_DECRYPT_STR_0("\8\70\210\172\248", "\168\38\44\161\195\150");
	end
	return LUAOBFUSACTOR_DECRYPT_STR_0("\131\245\135\123\62\241\137\0\147\195", "\118\224\156\226\22\80\136\214") .. key .. LUAOBFUSACTOR_DECRYPT_STR_0("\12\228\74\143\76", "\224\34\142\57");
end
local function getMetaPath()
	if useSubFolder then
		return CONFIG_FOLDER .. LUAOBFUSACTOR_DECRYPT_STR_0("\145\177\214\212\119\244\78\25\215\183\192\226\126\244\73\15\144\173\214\210\125", "\110\190\199\165\189\19\145\61");
	end
	return LUAOBFUSACTOR_DECRYPT_STR_0("\217\226\114\229\133\222\229\253\100\215\134\194\206\234\57\226\152\200\212", "\167\186\139\23\136\235");
end
local function fsFileExists(path)
	if hasIsFile then
		local ok, ex = pcall(isfile, path);
		if ok then
			return ex == true;
		end
	end
	if hasReadFile then
		local ok, body = pcall(readfile, path);
		return ok and (type(body) == LUAOBFUSACTOR_DECRYPT_STR_0("\9\161\154\4\20\178", "\109\122\213\232")) and (#body > 0);
	end
	return false;
end
local cfgSlotIdx = 1;
local cfgAutoLoad = true;
local uiHandles = {};
local cardHandles = {};
local configCard = nil;
local function setCfgStatus(msg)
	if (configCard and configCard['StatusLabel']) then
		configCard['StatusLabel']['Text'] = tostring(msg);
	end
end
local function saveMeta()
	if not hasWriteFile then
		return;
	end
	local okEnc, raw = pcall(function()
		return HttpService:JSONEncode({[LUAOBFUSACTOR_DECRYPT_STR_0("\253\251\173\36\199\243\186", "\80\142\151\194")]=cfgSlotIdx,[LUAOBFUSACTOR_DECRYPT_STR_0("\2\211\99\67\47\201\118\72", "\44\99\166\23")]=cfgAutoLoad});
	end);
	if (okEnc and (type(raw) == LUAOBFUSACTOR_DECRYPT_STR_0("\111\227\59\63\61\163", "\196\28\151\73\86\83"))) then
		pcall(writefile, getMetaPath(), raw);
	end
end
local function loadMeta()
	if not hasReadFile then
		return;
	end
	local mp = getMetaPath();
	if not fsFileExists(mp) then
		return;
	end
	local okR, raw = pcall(readfile, mp);
	if not (okR and (type(raw) == LUAOBFUSACTOR_DECRYPT_STR_0("\224\23\59\25\140\95", "\22\147\99\73\112\226\56\120")) and (#raw > 0)) then
		return;
	end
	local okD, data = pcall(function()
		return HttpService:JSONDecode(raw);
	end);
	if (okD and (type(data) == LUAOBFUSACTOR_DECRYPT_STR_0("\172\116\224\249\136", "\237\216\21\130\149"))) then
		if (type(data.slotIdx) == LUAOBFUSACTOR_DECRYPT_STR_0("\140\91\82\93\181\219", "\62\226\46\63\63\208\169")) then
			cfgSlotIdx = math.clamp(math.floor(data.slotIdx), 1, #CONFIG_SLOTS);
		end
		if (type(data.autoLoad) == LUAOBFUSACTOR_DECRYPT_STR_0("\231\22\90\143\26\12\33", "\62\133\121\53\227\127\109\79")) then
			cfgAutoLoad = data['autoLoad'];
		end
	end
end
local function syncAllUiFromState()
	for key, card in pairs(cardHandles) do
		if (card and (type(card.SetState) == LUAOBFUSACTOR_DECRYPT_STR_0("\22\1\60\246\194\167\173\30", "\194\112\116\82\149\182\206")) and (type(state[key]) == LUAOBFUSACTOR_DECRYPT_STR_0("\59\167\67\20\197\227\0", "\110\89\200\44\120\160\130"))) then
			pcall(function()
				card:SetState(state[key]);
			end);
		end
	end
	for key, ctrl in pairs(uiHandles) do
		if (ctrl and (type(ctrl.Set) == LUAOBFUSACTOR_DECRYPT_STR_0("\173\214\69\69\87\67\52\67", "\45\203\163\43\38\35\42\91")) and (state[key] ~= nil)) then
			pcall(ctrl.Set, state[key]);
		end
	end
	if not state['autoPlay'] then
		releaseAiMovement();
	end
	if not state['ballPredictor'] then
		hidePredictorParts();
	end
	if not state['courtHud'] then
		hudPill['Visible'] = false;
	end
	if not state['espOn'] then
		clearEsp();
	end
	LocalPlayer:SetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\225\141\211\52\175\160\64\208\138\196\38\148", "\52\178\229\188\67\231\201"), state['showHitboxes'] == true);
	applyFullbright(state.fullbright);
end
local function saveConfig(slotIdx)
	if not hasWriteFile then
		setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\7\114\16\17\249\93\53\32\72\92\5\245\80\38\97\9\94\11\183\75\49\40\85\85\2\254\80\38\104", "\67\65\33\48\100\151\60"));
		return false;
	end
	local idx = slotIdx or cfgSlotIdx;
	local payload = {};
	for k in pairs(DEFAULT_STATE) do
		payload[k] = state[k];
	end
	local okEnc, raw = pcall(function()
		return HttpService:JSONEncode(payload);
	end);
	if not (okEnc and (type(raw) == LUAOBFUSACTOR_DECRYPT_STR_0("\204\243\188\209\253\216", "\147\191\135\206\184"))) then
		setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\183\41\176\196\152\85\179\141\36\163\197\130\19\152\183\7\136\129\221\65\160\139\58", "\210\228\72\198\161\184\51"));
		return false;
	end
	local okW, wErr = pcall(writefile, getConfigPath(idx), raw);
	if not okW then
		setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\5\72\229\21\51\200\55\64\255\21\119\148\118", "\174\86\41\147\112\19") .. tostring(wErr));
		return false;
	end
	saveMeta();
	setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\104\1\155\14\33\85\81", "\203\59\96\237\107\69\111\113") .. (CONFIG_SLOTS[idx] or LUAOBFUSACTOR_DECRYPT_STR_0("\0\19\170\224\36\252\195", "\183\68\118\204\129\81\144")));
	return true;
end
local function loadConfig(slotIdx, silentIfMissing)
	if not hasReadFile then
		if not silentIfMissing then
			setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\40\158\48\241\5\131\24\172\121\232\10\128\2\168\48\172\5\141\78\191\117\229\15\132\7\161\117\173", "\226\110\205\16\132\107"));
		end
		return false;
	end
	local idx = slotIdx or cfgSlotIdx;
	local path = getConfigPath(idx);
	if not fsFileExists(path) then
		if not silentIfMissing then
			setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\206\206\240\205\88\171\208\236\214\85\177\131", "\33\139\163\128\185") .. (CONFIG_SLOTS[idx] or LUAOBFUSACTOR_DECRYPT_STR_0("\115\93\2\223\66\84\16", "\190\55\56\100")));
		end
		return false;
	end
	local okR, raw = pcall(readfile, path);
	if not (okR and (type(raw) == LUAOBFUSACTOR_DECRYPT_STR_0("\69\187\46\23\29\228", "\147\54\207\92\126\115\131")) and (#raw > 0)) then
		setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\33\62\52\121\77\120\12\56\57\120\9\36\77\36\59\111\8\127\9\48\55\113\8\62\11\56\57\120", "\30\109\81\85\29\109"));
		return false;
	end
	local okD, parsed = pcall(function()
		return HttpService:JSONDecode(raw);
	end);
	if not (okD and (type(parsed) == LUAOBFUSACTOR_DECRYPT_STR_0("\235\112\86\186\51", "\156\159\17\52\214\86\190"))) then
		setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\130\224\188\184\238\233\188\181\162\234\185\230\238\230\179\170\175\227\180\184\238\197\142\147\128", "\220\206\143\221"));
		return false;
	end
	local applied = 0;
	for k, defVal in pairs(DEFAULT_STATE) do
		local v = parsed[k];
		if (type(v) == type(defVal)) then
			state[k] = v;
			applied = applied + 1;
		end
	end
	syncAllUiFromState();
	saveMeta();
	setCfgStatus(string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\170\114\44\19\221\200\136\198\56\62\87\144\137\214\198\118\40\14\203\133", "\178\230\29\77\119\184\172"), CONFIG_SLOTS[idx] or LUAOBFUSACTOR_DECRYPT_STR_0("\209\187\12\26\98\244\225", "\152\149\222\106\123\23"), applied));
	return true;
end
local function resetConfigToDefaults()
	for k, v in pairs(DEFAULT_STATE) do
		state[k] = v;
	end
	syncAllUiFromState();
	setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\239\35\229\70\161\157\50\249\3\177\216\32\247\86\185\201\53", "\213\189\70\150\35"));
end
local function deleteConfig(slotIdx)
	local idx = slotIdx or cfgSlotIdx;
	local path = getConfigPath(idx);
	if not fsFileExists(path) then
		setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\97\90\96\0\70\91\115\72\91\90\52\12\74\89\113\28\74\15\52", "\104\47\53\20") .. (CONFIG_SLOTS[idx] or LUAOBFUSACTOR_DECRYPT_STR_0("\135\73\135\29\169\3\183", "\111\195\44\225\124\220")));
		return;
	end
	if hasDelFile then
		local ok = pcall(delfile, path);
		setCfgStatus((ok and (LUAOBFUSACTOR_DECRYPT_STR_0("\252\67\12\118\191\174\220\28\64", "\203\184\38\96\19\203") .. (CONFIG_SLOTS[idx] or LUAOBFUSACTOR_DECRYPT_STR_0("\29\118\127\64\219\53\103", "\174\89\19\25\33")))) or LUAOBFUSACTOR_DECRYPT_STR_0("\11\23\94\75\227\130\75\41\19\91\66\242\131", "\107\79\114\50\46\151\231"));
	elseif hasWriteFile then
		pcall(writefile, path, LUAOBFUSACTOR_DECRYPT_STR_0("\34\187", "\160\89\198\213\73\234\89\215"));
		setCfgStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\107\125\177\255\215\77\117\238\190", "\165\40\17\212\158") .. (CONFIG_SLOTS[idx] or LUAOBFUSACTOR_DECRYPT_STR_0("\193\220\14\50\51\233\205", "\70\133\185\104\83")));
	end
end
loadMeta();
local tabAuto = hub:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\37\80\80\37\137\52\73\69\51", "\169\100\37\36\74"), "A");
local tabTune = hub:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\45\136\180\85\13\130\172\68\64\193\226\101\20\142\174", "\48\96\231\194"), "M");
local tabVisual = hub:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\254\83\29\56\24\212\188\195\142\26\43\30\41", "\227\168\58\110\77\121\184\207"), "V");
local tabConfig = hub:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\88\51\177\70\184\220", "\197\27\92\223\32\209\187\17"), "C");
local botCard = hub:CreateModuleCard(tabAuto, {[LUAOBFUSACTOR_DECRYPT_STR_0("\45\94\206\254", "\155\99\63\163")]=LUAOBFUSACTOR_DECRYPT_STR_0("\163\248\225\172\172\144\141\145\145\129\184\157\194\243\174\153", "\228\226\177\193\237\217"),[LUAOBFUSACTOR_DECRYPT_STR_0("\16\181\48\229", "\134\84\208\67")]=LUAOBFUSACTOR_DECRYPT_STR_0("\50\185\146\83\83\184\148\93\16\167\149\28\17\173\138\80\95\236\149\89\1\186\131\79\95\236\150\93\0\191\131\79\95\236\140\73\30\188\149\28\85\236\149\76\26\167\131\79\92\174\138\83\16\167\149\28\16\160\131\93\29\160\159\28\5\165\135\28\29\173\146\85\5\169\198\127\28\162\146\78\28\160\149", "\60\115\204\230"),[LUAOBFUSACTOR_DECRYPT_STR_0("\207\59\248\67\243\59\255\101\244", "\16\135\90\139")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\113\108\22\50\64\80\125\80", "\24\52\20\102\83\46\52")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\237\33\40\48\6\197\35\14\42", "\111\164\79\65\68")]=state['autoPlay'],[LUAOBFUSACTOR_DECRYPT_STR_0("\239\215\138\202\39\235\202\234\151\223\58\255\213", "\138\166\185\227\190\78")]=LUAOBFUSACTOR_DECRYPT_STR_0("\226\112\201\50\18\63\89\248\96\196\57\86\33\0", "\121\171\20\165\87\50\67"),[LUAOBFUSACTOR_DECRYPT_STR_0("\233\54\154\62\184\12\193\61\189", "\98\166\88\217\86\217")]=function(v)
	state['autoPlay'] = v;
	if not v then
		releaseAiMovement();
	end
end});
cardHandles['autoPlay'] = botCard;
uiHandles['manualOverride'] = botCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\198\247\108\18\131\156\215\223\57\54\142\213\250\243\57\41\137\208\242\255\119\6\198\253\185\210", "\188\150\150\25\97\230"), state.manualOverride, function(v)
	state['manualOverride'] = v;
end);
uiHandles['attackIdx'] = botCard:AddDropdownRow(LUAOBFUSACTOR_DECRYPT_STR_0("\251\128\77\66\45\249\206\136\92\9\76\222\206\144\83\7", "\141\186\233\63\98\108"), ATTACK_MODES, state.attackIdx, function(idx)
	state['attackIdx'] = idx;
end);
uiHandles['serveIdx'] = botCard:AddDropdownRow(LUAOBFUSACTOR_DECRYPT_STR_0("\208\255\56\185\101\194\239\62\160\32\177\222\53\166\32", "\69\145\138\76\214"), SERVE_MODES, state.serveIdx, function(idx)
	state['serveIdx'] = idx;
end);
uiHandles['autoBlockDef'] = botCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\81\218\157\134\255\56\117\219\201\171\179\25\115\196\201\173\186\16\117\193\154\140", "\118\16\175\233\233\223"), state.autoBlockDef, function(v)
	state['autoBlockDef'] = v;
end);
uiHandles['autoReady'] = botCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\170\145\33\180\174\185\120\138\128\44\251\204\142\105\156\129\48\181\174\166\124\159\135\61\190\253", "\29\235\228\85\219\142\235"), state.autoReady, function(v)
	state['autoReady'] = v;
end);
local hitCard = hub:CreateModuleCard(tabAuto, {[LUAOBFUSACTOR_DECRYPT_STR_0("\19\213\183\216", "\50\93\180\218\189\23\46\71")]=LUAOBFUSACTOR_DECRYPT_STR_0("\238\161\73\74\65\223\92\158\133\78\88\75\145\96\215\176\79\73\86\156\0\243\165\85\89\69\208\8\255\183\72\69\87\200\1", "\40\190\196\59\44\36\188"),[LUAOBFUSACTOR_DECRYPT_STR_0("\24\64\207\183", "\109\92\37\188\212\154\29")]=LUAOBFUSACTOR_DECRYPT_STR_0("\37\250\176\204\113\78\22\230\163\196\52\72\23\175\151\211\56\81\1\163\228\243\48\73\23\163\228\231\56\76\1\163\228\194\63\94\68\205\168\204\50\81\68\238\176\131\62\74\16\230\169\194\61\26\12\230\176\193\62\66\68\251\173\206\56\84\3\175\179\203\56\86\1\175\189\204\36\26\9\224\178\198", "\58\100\143\196\163\81"),[LUAOBFUSACTOR_DECRYPT_STR_0("\50\67\48\144\43\72\241\27\9", "\110\122\34\67\195\95\41\133")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\80\169\75\75\216\113\180\95", "\182\21\209\59\42")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\158\89\204\9\40\191\187\120\203", "\222\215\55\165\125\65")]=state['autoHitOn'],[LUAOBFUSACTOR_DECRYPT_STR_0("\5\223\207\14\251\192\225\121\56\208\210\15\225", "\42\76\177\166\122\146\161\141")]=LUAOBFUSACTOR_DECRYPT_STR_0("\132\152\8\203\125", "\22\197\234\101\174\25"),[LUAOBFUSACTOR_DECRYPT_STR_0("\2\58\134\212\119\161\208\131\41", "\230\77\84\197\188\22\207\183")]=function(v)
	state['autoHitOn'] = v;
end});
cardHandles['autoHitOn'] = hitCard;
uiHandles['autoHitSpike'] = hitCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\216\1\210\243\204\145\245\39\255\17\197\232\204\146\224\60\242\17\134\179\204\149\249\37", "\85\153\116\166\156\236\193\144"), state.autoHitSpike, function(v)
	state['autoHitSpike'] = v;
end);
uiHandles['autoHitBump'] = hitCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\133\245\89\188\164\34\177\237\93\243\171\64\150\229\78\182\237\22\161\160\5\131\229\19\183\169", "\96\196\128\45\211\132"), state.autoHitBump, function(v)
	state['autoHitBump'] = v;
end);
uiHandles['autoHitBlock'] = hitCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\20\152\111\80\146\129\177\204\117\175\119\80\209\164", "\184\85\237\27\63\178\207\212"), state.autoHitBlock, function(v)
	state['autoHitBlock'] = v;
end);
uiHandles['autoHitDive'] = hitCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\41\76\29\80\72\125\0\73\13\25\58\94\30\92\73\23\36\86\30\31\42\88\5\83\65", "\63\104\57\105"), state.autoHitDive, function(v)
	state['autoHitDive'] = v;
end);
uiHandles['perfectTightness'] = hitCard:AddStepperRow(LUAOBFUSACTOR_DECRYPT_STR_0("\35\142\176\70\4\159\228\112\2\138\173\74\12\199\144\76\25\130\183\76\4\139\160\4\67\194\237", "\36\107\231\196"), 35, 100, state.perfectTightness, function(v)
	state['perfectTightness'] = v;
end);
local tuneCard = hub:CreateModuleCard(tabTune, {[LUAOBFUSACTOR_DECRYPT_STR_0("\115\180\175\130", "\231\61\213\194")]=LUAOBFUSACTOR_DECRYPT_STR_0("\36\162\43\118\4\168\51\103\73\235\125\64\29\172\41\51\36\162\57\122\15\164\56\97\26", "\19\105\205\93"),[LUAOBFUSACTOR_DECRYPT_STR_0("\141\13\205\130", "\95\201\104\190\225")]=LUAOBFUSACTOR_DECRYPT_STR_0("\140\199\200\203\161\223\129\249\174\199\202\253\191\206\196\202\227\139\235\219\162\219\233\203\166\204\201\218\227\139\224\205\187\194\206\192\239\249\196\205\160\221\196\220\182\139\135\142\135\194\213\204\160\211\129\248\166\216\212\207\163\139\243\203\174\200\201\142\187\222\207\199\161\204", "\174\207\171\161"),[LUAOBFUSACTOR_DECRYPT_STR_0("\197\255\30\192\236\214\249\235\30", "\183\141\158\109\147\152")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\9\17\246\13\34\13\227\8", "\108\76\105\134")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\194\203\184\245\199\234\201\158\239", "\174\139\165\209\129")]=state['tuneOn'],[LUAOBFUSACTOR_DECRYPT_STR_0("\138\189\235\213\207\2\124\75\183\178\246\212\213", "\24\195\211\130\161\166\99\16")]=LUAOBFUSACTOR_DECRYPT_STR_0("\117\23\230\47\88\86\117\23\232\56\64", "\118\38\99\137\76\51"),[LUAOBFUSACTOR_DECRYPT_STR_0("\210\40\38\26\8\46\250\35\1", "\64\157\70\101\114\105")]=function(v)
	state['tuneOn'] = v;
	if not v then
		local _, _, hum = getCharParts();
		if hum then
			local st = (Stats['walkSpeed'] and pcall(Stats.walkSpeed, {[LUAOBFUSACTOR_DECRYPT_STR_0("\115\184\162\230\20", "\112\32\200\199\131")]=1}) and 21) or 21.88;
			hum['WalkSpeed'] = st;
		end
	end
end});
cardHandles['tuneOn'] = tuneCard;
uiHandles['walkSpeedOn'] = tuneCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\3\70\89\170\209\162\38\41\16\107\185\207\160\17\60\85\89\188", "\66\76\48\60\216\163\203"), state.walkSpeedOn, function(v)
	state['walkSpeedOn'] = v;
end);
uiHandles['walkSpeedVal'] = tuneCard:AddStepperRow(LUAOBFUSACTOR_DECRYPT_STR_0("\141\135\117\248\108\222\33\191\130\57\187\76\218\49\190\149\54\224\22", "\68\218\230\25\147\63\174"), 18, 65, state.walkSpeedVal, function(v)
	state['walkSpeedVal'] = v;
end);
uiHandles['jumpScalePct'] = tuneCard:AddStepperRow(LUAOBFUSACTOR_DECRYPT_STR_0("\135\63\94\92\246\133\47\90\75\190\185\106\96\79\183\161\47\19\4\243\228", "\214\205\74\51\44"), 100, 220, state.jumpScalePct, function(v)
	state['jumpScalePct'] = v;
end);
uiHandles['cooldownPct'] = tuneCard:AddStepperRow(LUAOBFUSACTOR_DECRYPT_STR_0("\219\79\246\245\120\244\12\193\243\120\246\72\237\235\121\186\4\167\181", "\23\154\44\130\156"), 45, 100, state.cooldownPct, function(v)
	state['cooldownPct'] = v;
end);
uiHandles['reachScalePct'] = tuneCard:AddStepperRow(LUAOBFUSACTOR_DECRYPT_STR_0("\57\175\185\172\57\11\81\144\164\189\35\18\29\230\158\173\55\31\20\230\229\235\127", "\115\113\198\205\206\86"), 100, 160, state.reachScalePct, function(v)
	state['reachScalePct'] = v;
end);
local utilCard = hub:CreateModuleCard(tabTune, {[LUAOBFUSACTOR_DECRYPT_STR_0("\170\86\243\95", "\58\228\55\158")]=LUAOBFUSACTOR_DECRYPT_STR_0("\149\139\217\34\53\185\60\177\154\156\110\8\191\52\189\135\217\32\59\237\115\244\189\197\58\51\191\60\181\133", "\85\212\233\176\78\92\205"),[LUAOBFUSACTOR_DECRYPT_STR_0("\110\93\155\225", "\130\42\56\232")]=LUAOBFUSACTOR_DECRYPT_STR_0("\203\160\48\236\0\43\248\188\35\228\69\45\249\245\33\242\85\54\250\165\33\231\0\62\232\188\40\234\84\38\170\188\42\163\82\62\230\185\45\230\83\115\170\148\42\247\73\114\203\147\15\175\0\11\248\180\45\237\73\49\237\245\98\163\116\42\254\186\54\234\65\51\170\166\44\236\82\43\233\160\48\240", "\95\138\213\68\131\32"),[LUAOBFUSACTOR_DECRYPT_STR_0("\2\41\178\112\97\35\60\162\75", "\22\74\72\193\35")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\4\120\247\107\56\120\240\77\63", "\56\76\25\132")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\123\217\187\39\193\90\196\175", "\175\62\161\203\70")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\21\211\202\7\60\61\209\240\7\52\40\200\208", "\85\92\189\163\115")]=LUAOBFUSACTOR_DECRYPT_STR_0("\27\169\49\60\48", "\88\73\204\80")});
uiHandles['autoAbility'] = utilCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\15\150\4\73\105\238\60\138\23\65\44\200\110\162\18\79\37\211\58\154\80\79\39\154\28\130\28\74\48", "\186\78\227\112\38\73"), state.autoAbility, function(v)
	state['autoAbility'] = v;
end);
uiHandles['antiAfk'] = utilCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\221\89\233\92\30\91\218\124\189\29\127\127\234\82\241\116\80\110\245\65\244\65\74\58\183\23\203\92\65\110\233\86\241\96\64\127\238\30", "\26\156\55\157\53\51"), state.antiAfk, function(v)
	state['antiAfk'] = v;
end);
utilCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\191\200\23\206\182\16\184\202\23\208\182\89\130\223\86\251\185\92\128\152\56\214\175", "\48\236\184\118\185\216"), LUAOBFUSACTOR_DECRYPT_STR_0("\199\188\91\60", "\84\133\221\55\80\175"), function()
	if (Remotes and Remotes:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\137\245\37\175\201\85\179\224", "\60\221\135\68\198\167"))) then
		pcall(function()
			Remotes['Training']:FireServer(LUAOBFUSACTOR_DECRYPT_STR_0("\204\188\244\143", "\185\142\221\152\227\34"));
		end);
		pcall(function()
			Remotes['Training']:FireServer(LUAOBFUSACTOR_DECRYPT_STR_0("\107\192\69\236\70", "\151\56\165\55\154\35\83"));
		end);
	end
end);
utilCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\133\77\17\235\178\3\74\174\133\91\12\250\224\119\23\239\169\77\12\224\167\3\40\225\164\70", "\142\192\35\101"), LUAOBFUSACTOR_DECRYPT_STR_0("\226\122\46\164\235\137\236\34\196\116\32\173", "\118\182\21\73\195\135\236\204"), function()
	if (Remotes and Remotes:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\60\46\27\73\10\4\243\15", "\157\104\92\122\32\100\109"))) then
		local inTrain = MatchState and (MatchState:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\142\169\203\207", "\203\195\198\175\170\93\71\237")) == LUAOBFUSACTOR_DECRYPT_STR_0("\26\89\63\220\95\24\242\41", "\156\78\43\94\181\49\113"));
		pcall(function()
			Remotes['Training']:FireServer((inTrain and LUAOBFUSACTOR_DECRYPT_STR_0("\87\240\205\183", "\25\18\136\164\195\107\35")) or LUAOBFUSACTOR_DECRYPT_STR_0("\219\57\168\93\102", "\216\136\77\201\47\18\220\161"));
		end);
	end
end);
utilCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\30\231\34\202\72\255\151\63\254\46\212\28\156\182\56\248\36\200\1\221\142", "\226\77\140\75\186\104\188"), LUAOBFUSACTOR_DECRYPT_STR_0("\138\197\217\47\15\141\219\196", "\47\217\174\176\95"), function()
	if (Remotes and Remotes:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\140\200\98\13\160\93\121\42", "\70\216\189\22\98\210\52\24"))) then
		pcall(function()
			Remotes['Tutorial']:FireServer(LUAOBFUSACTOR_DECRYPT_STR_0("\233\212\170\151", "\179\186\191\195\231"));
		end);
	end
end);
utilCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\223\54\10\225\185\13\29\229\253\38\88\215\240\56\22\229\245", "\132\153\95\120"), LUAOBFUSACTOR_DECRYPT_STR_0("\131\183\15\41\238", "\192\209\210\110\77\151\186"), function()
	if (Remotes and Remotes:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\210\6\35\237\230", "\164\128\99\66\137\159"))) then
		pcall(function()
			Remotes['Ready']:FireServer(nil);
		end);
	end
end);
local visCard = hub:CreateModuleCard(tabVisual, {[LUAOBFUSACTOR_DECRYPT_STR_0("\46\136\228\187", "\222\96\233\137")]=LUAOBFUSACTOR_DECRYPT_STR_0("\145\186\179\29\135\235\245\170\255\231\61\137\255\252\249\131\181\26\140\250\243\173\188\181\95\206\179\211\184\190\162\13\137", "\144\217\211\199\127\232\147"),[LUAOBFUSACTOR_DECRYPT_STR_0("\220\42\45\43", "\36\152\79\94\72\181\37\98")]=LUAOBFUSACTOR_DECRYPT_STR_0("\245\205\78\51\195\149\78\49\151\214\66\48\217\152\79\54\195\218\72\39\210\203\11\127\219\209\81\58\151\250\70\51\219\245\70\43\223\152\75\62\217\220\78\49\208\152\87\45\210\220\78\60\195\215\85\127\197\209\73\56\155\152\97\16\225\152\1\127\231\212\70\38\210\202\7\26\228\232", "\95\183\184\39"),[LUAOBFUSACTOR_DECRYPT_STR_0("\157\62\244\21\67\137\22\182\55", "\98\213\95\135\70\52\224")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\214\162\218\68\64\255\183\220\100", "\52\158\195\169\23")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\95\164\34\117\136\49\126\143", "\235\26\220\82\20\230\85\27")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\161\175\224\214\125\137\173\218\214\117\156\180\250", "\20\232\193\137\162")]=LUAOBFUSACTOR_DECRYPT_STR_0("\18\205\192\162\238\143\3\126\48\159\228\165\243\133\1\116", "\17\66\191\165\198\135\236\119")});
uiHandles['showHitboxes'] = visCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\40\174\163\22\191\198\233\222\1\239\134\26\235\234\227\201\10\188\238\91\204\224\227\198\39\166\186\17\240\240\233\194\70", "\177\111\207\206\115\159\136\140"), state.showHitboxes, function(v)
	state['showHitboxes'] = v;
	LocalPlayer:SetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\54\129\31\3\252\70\75\7\134\8\17\199", "\63\101\233\112\116\180\47"), v);
end);
uiHandles['ballPredictor'] = visCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\225\58\225\30\184\2\209\58\231\23\251\34\204\41\244\82\190\118\239\58\227\22\241\56\196\123\223\27\246\49", "\86\163\91\141\114\152"), state.ballPredictor, function(v)
	state['ballPredictor'] = v;
	if not v then
		hidePredictorParts();
	end
end);
uiHandles['courtHud'] = visCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\124\5\57\80\53\70\25\96\51\14\86\7\113\126\63\71\25\109\51\10\90\7\120", "\90\51\107\20\19"), state.courtHud, function(v)
	state['courtHud'] = v;
	if not v then
		hudPill['Visible'] = false;
	end
end);
uiHandles['fovOverride'] = visCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\174\229\150\251\50\128\176\166\238\48\136\226\132\175\27\162\198", "\93\237\144\229\143"), state.fovOverride, function(v)
	state['fovOverride'] = v;
	if (not v and Workspace['CurrentCamera']) then
		Workspace['CurrentCamera']['FieldOfView'] = origCameraFov;
	end
end);
uiHandles['fovValue'] = visCard:AddStepperRow(LUAOBFUSACTOR_DECRYPT_STR_0("\54\247\253\28\25\71\85\208\223\47", "\38\117\150\144\121\107"), 26, 70, state.fovValue, function(v)
	state['fovValue'] = v;
end);
uiHandles['espOn'] = visCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\29\183\239\35\40\169\174\31\30\139", "\90\77\219\142"), state.espOn, function(v)
	state['espOn'] = v;
	if not v then
		clearEsp();
	end
end);
uiHandles['fullbright'] = visCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\192\17\45\53\78\21\115\225\12\53", "\26\134\100\65\89\44\103"), state.fullbright, function(v)
	state['fullbright'] = v;
	applyFullbright(v);
end);
visCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\196\237\60\44\165\245\163\3\32\182\248\243\36\99\135\253\230\49\45\168\232", "\196\145\131\80\67"), LUAOBFUSACTOR_DECRYPT_STR_0("\43\190\10\7\25\236", "\136\126\208\102\104\120"), function()
	hub:Unload();
end);
local fsStr = (hasWriteFile and hasReadFile and (LUAOBFUSACTOR_DECRYPT_STR_0("\74\143\207\71\182\18\33\17\75\134\193\87\245\18", "\49\24\234\174\35\207\50\93") .. (CONFIG_SLOTS[cfgSlotIdx] or LUAOBFUSACTOR_DECRYPT_STR_0("\40\247\251\137\100\0\230", "\17\108\146\157\232")))) or LUAOBFUSACTOR_DECRYPT_STR_0("\109\240\84\248\33\169\93\194\29\225\46\170\71\198\84\226\33\232\95\203\29\254\111\173\83\198\23\248\59\167\89", "\200\43\163\116\141\79");
configCard = hub:CreateModuleCard(tabConfig, {[LUAOBFUSACTOR_DECRYPT_STR_0("\145\55\48\134", "\131\223\86\93\227\208\148")]=LUAOBFUSACTOR_DECRYPT_STR_0("\192\74\184\176\20\178\163\118\183\160\24\167\163\3\246\134\15\186\229\76\186\179\14", "\213\131\37\214\214\125"),[LUAOBFUSACTOR_DECRYPT_STR_0("\2\46\54\188", "\129\70\75\69\223")]=LUAOBFUSACTOR_DECRYPT_STR_0("\117\202\229\236\48\175\74\196\242\237\48\175\71\222\231\230\49\227\73\202\247\165\60\224\84\139\225\236\111\234\82\139\242\229\112\175\112\196\255\229\121\246\68\202\255\229\60\220\79\207\246\250\107\230\86\206\179\250\121\251\82\194\253\238\111", "\143\38\171\147\137\28"),[LUAOBFUSACTOR_DECRYPT_STR_0("\248\131\170\192\20\234\192\211\138", "\180\176\226\217\147\99\131")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\251\184\60\52\199\184\59\18\192", "\103\179\217\79")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\111\175\12\212\79\136\166\78", "\195\42\215\124\181\33\236")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\36\87\62\42\44\249\1\106\35\63\49\237\30", "\152\109\57\87\94\69")]=fsStr});
configCard:AddDropdownRow(LUAOBFUSACTOR_DECRYPT_STR_0("\218\216\4\165\183\213\20\152\235\216\12\170\178\215\20\155\245\216\30", "\200\153\183\106\195\222\178\52"), CONFIG_SLOTS, cfgSlotIdx, function(idx)
	cfgSlotIdx = idx;
	saveMeta();
	local exists = fsFileExists(getConfigPath(idx));
	setCfgStatus(string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\1\239\135\41\19\26\119\240\200\117\12\73\123", "\58\82\131\232\93\41"), CONFIG_SLOTS[idx] or LUAOBFUSACTOR_DECRYPT_STR_0("\167\82\214\20\72\51\151", "\95\227\55\176\117\61"), (exists and LUAOBFUSACTOR_DECRYPT_STR_0("\43\127\53\78\175", "\203\120\30\67\43")) or LUAOBFUSACTOR_DECRYPT_STR_0("\212\40\93\251\192", "\185\145\69\45\143")));
end);
configCard:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\171\10\13\169\145\166\16\24\162\156\185\26\21\163\223\158\26\29\230\255\133\17\31\175\219\202\16\23\230\239\158\30\11\178", "\188\234\127\121\198"), cfgAutoLoad, function(v)
	cfgAutoLoad = v;
	saveMeta();
end);
configCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\11\51\5\134\120\17\6\145\42\55\29\151\120\1\22\151\44\59\29\132\43\114\7\140\120\1\31\140\44", "\227\88\82\115"), LUAOBFUSACTOR_DECRYPT_STR_0("\112\30\172\162\66\80\76\17\188\174\5", "\19\35\127\218\199\98"), function()
	saveConfig(cfgSlotIdx);
end);
configCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\48\244\11\230\92\200\15\246\8\242\4\229\15\187\12\240\19\246\74\209\16\244\30", "\130\124\155\106"), LUAOBFUSACTOR_DECRYPT_STR_0("\249\196\247\171\227\213\115\177\211\194\241", "\223\181\171\150\207\195\150\28"), function()
	loadConfig(cfgSlotIdx, false);
end);
configCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\126\63\240\171\29\12\27\239\162\73\127\63\247\186\0\66\61\240\238\29\67\122\199\171\15\77\47\239\186\26", "\105\44\90\131\206"), LUAOBFUSACTOR_DECRYPT_STR_0("\205\229\161\188\28", "\94\159\128\210\217\104"), function()
	resetConfigToDefaults();
end);
configCard:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\116\252\10\186\75\122\185\73\81\239\3\187\31\76\245\117\68\185\32\182\83\122", "\26\48\153\102\223\63\31\153"), LUAOBFUSACTOR_DECRYPT_STR_0("\38\69\225\246\22\69", "\147\98\32\141"), function()
	deleteConfig(cfgSlotIdx);
end);
if cfgAutoLoad then
	loadConfig(cfgSlotIdx, true);
end
if VirtualUser then
	hub:TrackConn(LocalPlayer['Idled']:Connect(function()
		if (hub:IsRunning() and state['antiAfk']) then
			pcall(function()
				VirtualUser:CaptureController();
				VirtualUser:ClickButton2(Vector2.new());
			end);
		end
	end));
end
hub:TrackConn(RunService['RenderStepped']:Connect(function()
	if not hub:IsRunning() then
		return;
	end
	local stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\11\87\226\216\18", "\43\120\35\131\170\102\54");
	local okStep, errStep = xpcall(function()
		local now = os.clock();
		stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\87\14\134\164", "\228\52\102\231\214\197\208");
		local _, hrp, hum = getCharParts();
		local inMatch = LocalPlayer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\55\238\88\203\254\136\17", "\182\126\128\21\170\138\235\121")) == true;
		local teamDir, teamName = getTeamDir();
		local facing = (Controls and Controls['Facing']) or teamDir;
		local grounded = (Controls and Controls['Grounded']) ~= false;
		local keyDir = (Controls and Controls['Axis']) or 0;
		local onCool = Controls and (type(Controls.CooldownUntil) == LUAOBFUSACTOR_DECRYPT_STR_0("\133\207\56\228\131\1", "\102\235\186\85\134\230\115\80")) and (now < Controls['CooldownUntil']);
		local courtZ = getCourtZ();
		local ballPos = getLiveBallPos();
		stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\64\13\50\84\77\210\45\65", "\66\55\108\94\63\18\180");
		if (state['tuneOn'] and state['walkSpeedOn'] and hum and hrp) then
			hum['WalkSpeed'] = tonumber(state.walkSpeedVal) or 28;
		end
		if (state['fovOverride'] and Workspace['CurrentCamera']) then
			Workspace['CurrentCamera']['FieldOfView'] = tonumber(state.fovValue) or 45;
		end
		stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\0\152\139\50\24\85\22\129", "\57\116\237\229\87\71");
		if tuneCard['StatusLabel'] then
			tuneCard['StatusLabel']['Text'] = (state['tuneOn'] and string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\153\129\201\189\50\234\7\128\156\221\189\50\234\2\239\241\206\195\45\171\67\239\244\173\213\82\207\100\130\235\168\227\50\171", "\39\202\209\141\135\23\142"), state.walkSpeedVal, state.jumpScalePct, state.cooldownPct, state.reachScalePct)) or LUAOBFUSACTOR_DECRYPT_STR_0("\204\39\6\9\57\184\204\39\8\30\33", "\152\159\83\105\106\82");
		end
		stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\145\212\84\246\246\95\128\202\82", "\60\225\166\49\146\169");
		if (currentSeg and not currentSeg['static'] and not currentHeldBy and ((now - lastBallSegAt) < 6)) then
			local okL, lx, lt = pcall(BallMath.predictLanding, currentSeg, getBallNowTime());
			if (okL and (type(lx) == LUAOBFUSACTOR_DECRYPT_STR_0("\33\11\34\40\4\21", "\103\79\126\79\74\97"))) then
				predLandX = lx;
				predLandTime = tonumber(lt);
			end
		else
			predLandX = nil;
			predLandTime = nil;
		end
		stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\170\109\214\119\97\12\179\108", "\122\218\31\179\19\62");
		if (state['ballPredictor'] and predLandX and currentSeg and not currentSeg['static'] and not currentHeldBy) then
			local halfC = (Config and tonumber(Config.COURT_HALF)) or 54.76;
			local inBounds = math.abs(predLandX) <= halfC;
			local col = (inBounds and Color3.fromRGB(95, 225, 255)) or Color3.fromRGB(255, 95, 105);
			landRing['Color'] = col;
			landRing['CFrame'] = CFrame.new(predLandX, (Config['FLOOR_Y'] or 0) + 0.12, courtZ) * CFrame.Angles(0, 0, math['pi'] * 0.5);
			local tNow = getBallNowTime();
			local totalDt = math.max(0.15, (predLandTime or (tNow + 1)) - tNow);
			for i = 1, #arcDots do
				local st = tNow + (totalDt * (i / (#arcDots + 1)));
				local okP, sp = pcall(function()
					local ds = BallMath.drawSeg(currentSeg, st);
					return BallMath.posAt(ds, st);
				end);
				if (okP and (typeof(sp) == LUAOBFUSACTOR_DECRYPT_STR_0("\133\211\206\213\198\179\22", "\37\211\182\173\161\169\193"))) then
					arcDots[i]['Color'] = col;
					arcDots[i]['CFrame'] = CFrame.new(sp.X, math.max(sp.Y, Config['BALL_RADIUS'] or 1.2), courtZ);
				else
					arcDots[i]['CFrame'] = CFrame.new(0, -500, 0);
				end
			end
		else
			hidePredictorParts();
		end
		stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\231\51\65\213\23\115\172\243", "\217\151\90\45\185\72\27");
		if (inMatch and state['courtHud'] and ballPos and hrp) then
			hudPill['Visible'] = true;
			local eta = (predLandTime and math.max(0, predLandTime - getBallNowTime())) or 0;
			local landStr = (predLandX and string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\239\93\201\54\12\131\57\169\67\80\131\52\162\1\22\134\50\181\20\69\138", "\54\163\28\135\114"), predLandX, ((math.abs(predLandX) <= (Config['COURT_HALF'] or 54.76)) and LUAOBFUSACTOR_DECRYPT_STR_0("\1\245", "\31\72\187\61\226\46")) or LUAOBFUSACTOR_DECRYPT_STR_0("\236\51\119", "\68\163\102\35\178\39\30"), eta)) or LUAOBFUSACTOR_DECRYPT_STR_0("\146\81\244\227\89\245\206\92", "\113\222\16\186\167\99\213\227");
			local phase = (MatchState and tostring(MatchState:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\30\6\250\229\43", "\150\78\110\155")) or "")) or "";
			pillLabel['Text'] = string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\192\214\103\253\228\60\158\108\169\159\111\164\234\79\185\12\192\139\118\231\237\94\163\0\192\214\103\253\228\42\229\5\129", "\32\229\165\71\129\196\126\223"), phase, ballPos.X, ballPos.Y, landStr, (Config['NextTouchNumber'] and Config.NextTouchNumber(MatchState, teamName)) or 1);
		else
			hudPill['Visible'] = false;
		end
		stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\194\156\208\142\190\216\202\154\199", "\181\163\233\164\225\225");
		if (state['autoReady'] and not inMatch and ((now - lastReadyAt) > 2)) then
			lastReadyAt = now;
			if (Remotes and Remotes:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\98\142\63\115\73", "\23\48\235\94"))) then
				pcall(function()
					Remotes['Ready']:FireServer(nil);
				end);
			end
		end
		if (state['antiAfk'] and ((now - lastAfkPingAt) > 6)) then
			lastAfkPingAt = now;
			if (Remotes and Remotes:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\80\223\206\88\91\18\209\104\211\206\84\67\42", "\178\28\186\184\61\55\83"))) then
				pcall(function()
					Remotes['LevelActivity']:FireServer();
				end);
			end
		end
		if (state['autoAbility'] and inMatch and ((now - lastAbilityAt) > 1)) then
			local charges = tonumber(LocalPlayer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\229\207\78\48\251\26\236\231\197\70\46\245\11\230", "\149\164\173\39\92\146\110"))) or 0;
			if ((charges > 0) and Remotes and Remotes:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\198\52\21\62\24\18\255\46\4\6", "\123\147\71\112\127\122"))) then
				lastAbilityAt = now;
				pcall(function()
					Remotes['UseAbility']:FireServer();
				end);
			end
		end
		stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\193\204\150\114\78\243\202\131\101\67", "\38\172\173\226\17");
		if not (inMatch and hrp and hum and (hum['Health'] > 0)) then
			releaseAiMovement();
			if botCard['StatusLabel'] then
				botCard['StatusLabel']['Text'] = (state['autoPlay'] and LUAOBFUSACTOR_DECRYPT_STR_0("\122\16\37\251\68\31\43\175\75\30\62\175\64\16\56\236\69\95\98\161", "\143\45\113\76")) or LUAOBFUSACTOR_DECRYPT_STR_0("\145\188\16\57", "\92\216\216\124");
			end
			return;
		end
		local serving = Controls['IsServing'] and (Controls.IsServing() == true);
		local holding = Controls['IsHolding'] and (Controls.IsHolding() == true);
		local touchSide = MatchState and MatchState:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\111\61\185\67\245\104\59\168\69", "\157\59\82\204\32"));
		local nextTouch = (Config['NextTouchNumber'] and Config.NextTouchNumber(MatchState, teamName)) or 1;
		local oppOnSide = (ballPos and ((ballPos['X'] * teamDir) > 0)) or (predLandX and ((predLandX * teamDir) > 0));
		stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\57\55\220\234\229\235\202", "\209\88\94\131\154\137\138\179");
		if state['autoPlay'] then
			local userBusy = state['manualOverride'] and isUserHoldingMove();
			if serving then
				if not userBusy then
					setTouchMoveDir(0);
				end
				if holding then
					if (((now - lastServeTossAt) > 1.5) and ((now - lastActionPressAt) > 0.45)) then
						lastServeTossAt = now;
						lastActionPressAt = now;
						safeTouchPress({LUAOBFUSACTOR_DECRYPT_STR_0("\27\164\214\106\27", "\66\72\193\164\28\126\67\81")});
					end
				elseif (ballPos and not onCool and ((now - lastActionPressAt) > 0.16)) then
					local useJumpServe = state['serveIdx'] == 2;
					if (useJumpServe and grounded and ((ballPos['Y'] > 9) or ((now - lastServeTossAt) > 0.25)) and ((now - lastJumpPressAt) > 0.8)) then
						lastJumpPressAt = now;
						safeTouchPress({LUAOBFUSACTOR_DECRYPT_STR_0("\205\57\165\72", "\22\135\76\200\56\70")});
					elseif ((math.abs(ballPos['X'] - hrp['Position']['X']) <= 8.5) and (math.abs(ballPos['Y'] - (hrp['Position']['Y'] + 3.2)) <= 6.5)) then
						lastActionPressAt = now;
						safeTouchPress({LUAOBFUSACTOR_DECRYPT_STR_0("\190\53\234\50\88", "\129\237\80\152\68\61")});
					end
				end
				if botCard['StatusLabel'] then
					botCard['StatusLabel']['Text'] = LUAOBFUSACTOR_DECRYPT_STR_0("\112\129\94\179\47\18\74\71\161\10\244", "\56\49\200\100\147\124\119");
				end
			elseif ballPos then
				local mySideSign = -teamDir;
				local halfW = (Config['COURT_HALF'] or 54.76) - 2;
				local targetX = mySideSign * 22;
				if (predLandX and ((predLandX * mySideSign) > 0)) then
					targetX = math.clamp(predLandX * mySideSign, 2.2, halfW) * mySideSign;
					if (((nextTouch >= 2) or (MatchState and (MatchState:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\252\54\190\227\201", "\144\172\94\223")) == LUAOBFUSACTOR_DECRYPT_STR_0("\22\14\174\75\61", "\39\68\111\194")))) and ((ballPos['Y'] > 11) or (predLandTime and ((predLandTime - getBallNowTime()) > 0.6)))) then
						local adj = math.clamp(targetX - (teamDir * 1.4), -halfW, halfW);
						if ((adj * mySideSign) > 1.8) then
							targetX = adj;
						end
					end
				elseif ((ballPos['X'] * mySideSign) > 0) then
					targetX = math.clamp(ballPos['X'] * mySideSign, 2.2, halfW) * mySideSign;
				elseif state['autoBlockDef'] then
					targetX = mySideSign * 3;
				end
				local dx = targetX - hrp['Position']['X'];
				if not userBusy then
					if (math.abs(dx) > 1.1) then
						setTouchMoveDir(((dx > 0) and 1) or -1);
					else
						setTouchMoveDir(0);
					end
				else
					releaseAiMovement();
				end
				local eta = (predLandTime and (predLandTime - getBallNowTime())) or 9;
				if (grounded and not onCool and ((now - lastJumpPressAt) > 0.55)) then
					local nearBallX = math.abs(ballPos['X'] - hrp['Position']['X']) <= 7.5;
					local wantSpikeJump = ((ballPos['X'] * mySideSign) > 1.2) and nearBallX and (ballPos['Y'] >= 8.5) and (ballPos['Y'] <= 20.5) and (eta <= 0.72) and ((nextTouch >= 2) or (ballPos['Y'] >= 11.5));
					local wantBlockJump = state['autoBlockDef'] and oppOnSide and (math.abs(hrp['Position'].X) <= 8.5) and (math.abs(ballPos.X) <= 9.5) and (ballPos['Y'] >= 7.5) and (ballPos['Y'] <= 18) and (touchSide ~= teamName);
					if (wantSpikeJump or wantBlockJump) then
						lastJumpPressAt = now;
						safeTouchPress({LUAOBFUSACTOR_DECRYPT_STR_0("\252\179\234\215", "\215\182\198\135\167\25")});
					end
				end
				if botCard['StatusLabel'] then
					botCard['StatusLabel']['Text'] = string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\172\96\176\8\185\72\248\79\136\93\170\112\208\12\164\25\139\9\162\76\149\20\175\6\220\79\163\8\145\9\222\13\137", "\40\237\41\138"), targetX, dx, nextTouch);
				end
			else
				if not userBusy then
					setTouchMoveDir(0);
				end
				if botCard['StatusLabel'] then
					botCard['StatusLabel']['Text'] = LUAOBFUSACTOR_DECRYPT_STR_0("\230\93\160\184\126\213\117\249\243\67\201\115\180\182\4", "\42\167\20\154\152");
				end
			end
		else
			releaseAiMovement();
		end
		stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\75\235\182\77\78\41\67\234", "\65\42\158\194\34\17");
		if ((state['autoPlay'] or state['autoHitOn']) and ballPos and not serving and not onCool and ((now - lastActionPressAt) > 0.14)) then
			local thresh = math.clamp((tonumber(state.perfectTightness) or 75) / 100, 0.35, 1);
			local pos = hrp['Position'];
			local mySideSign = -teamDir;
			if not grounded then
				local dBlock = ((state['autoHitBlock'] or (state['autoPlay'] and state['autoBlockDef'])) and (math.abs(pos.X) <= ((Config['Actions'] and Config['Actions']['Block'] and Config['Actions']['Block']['NetRange']) or 9)) and ((ballPos['X'] * teamDir) >= -1.5) and computeActionDistNorm(LUAOBFUSACTOR_DECRYPT_STR_0("\56\43\93\15\38", "\142\122\71\50\108\77\141\123"), pos, ballPos, facing, keyDir)) or math['huge'];
				local dSpike = (state['autoHitSpike'] and computeActionDistNorm(LUAOBFUSACTOR_DECRYPT_STR_0("\38\178\246\19\62", "\91\117\194\159\120"), pos, ballPos, facing, keyDir)) or math['huge'];
				local dTip = (state['autoHitSpike'] and computeActionDistNorm(LUAOBFUSACTOR_DECRYPT_STR_0("\46\20\46", "\68\122\125\94\120\85\145"), pos, ballPos, facing, keyDir)) or math['huge'];
				if (dBlock <= math.min(0.95, thresh + 0.15)) then
					lastActionPressAt = now;
					safeTouchPress({LUAOBFUSACTOR_DECRYPT_STR_0("\53\16\192\93\195", "\218\119\124\175\62\168\185")});
				elseif (state['autoPlay'] and (state['attackIdx'] == 2) and (dTip <= math.min(0.92, thresh + 0.1))) then
					lastActionPressAt = now;
					safeTouchPress({LUAOBFUSACTOR_DECRYPT_STR_0("\145\249\88", "\164\197\144\40")});
				elseif (state['autoPlay'] and (state['attackIdx'] == 3) and ((ballPos['X'] * mySideSign) < 4.5) and (math.abs(pos.X) < 6.5) and (dTip <= 0.7) and (math.random() < 0.3)) then
					lastActionPressAt = now;
					safeTouchPress({LUAOBFUSACTOR_DECRYPT_STR_0("\183\249\186", "\214\227\144\202\235\189")});
				elseif (dSpike <= thresh) then
					lastActionPressAt = now;
					safeTouchPress({LUAOBFUSACTOR_DECRYPT_STR_0("\222\181\142\112\21", "\92\141\197\231\27\112\211\51")});
				end
			else
				local dPass = (state['autoHitBump'] and computeActionDistNorm(LUAOBFUSACTOR_DECRYPT_STR_0("\214\254\153\176", "\177\134\159\234\195"), pos, ballPos, facing, keyDir)) or math['huge'];
				if (dPass <= math.min(0.92, thresh + 0.12)) then
					lastActionPressAt = now;
					safeTouchPress({LUAOBFUSACTOR_DECRYPT_STR_0("\159\254\50\176", "\169\221\139\95\192")});
				elseif (state['autoHitDive'] and (ballPos['Y'] <= 4.6) and ((ballPos['X'] * mySideSign) > 0.5)) then
					local dSlide = computeActionDistNorm(LUAOBFUSACTOR_DECRYPT_STR_0("\237\135\118\59\39", "\70\190\235\31\95\66"), pos, ballPos, facing, keyDir);
					if (dSlide <= 0.96) then
						lastActionPressAt = now;
						safeTouchPress({LUAOBFUSACTOR_DECRYPT_STR_0("\158\235\12\227", "\133\218\130\122\134")});
					end
				end
			end
		end
		stepStage = LUAOBFUSACTOR_DECRYPT_STR_0("\52\246\247\251\208\161\52", "\88\92\159\131\164\188\195");
		if hitCard['StatusLabel'] then
			hitCard['StatusLabel']['Text'] = string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\197\61\255\87\151\223\212\135\38\171\69\210\248\206\218\110\250\79\146\174\157\156\110\250\88", "\189\224\78\223\43\183\139"), (state['autoHitOn'] and LUAOBFUSACTOR_DECRYPT_STR_0("\15\238\135\19\197", "\161\78\156\234\118")) or LUAOBFUSACTOR_DECRYPT_STR_0("\136\177\207", "\188\199\215\169"), state.perfectTightness, (grounded and LUAOBFUSACTOR_DECRYPT_STR_0("\219\27\80\110\230\248\73\23\89\253\241\25\16\95\225\234\12\22", "\136\156\105\63\27")) or LUAOBFUSACTOR_DECRYPT_STR_0("\58\133\107\116\83\191\105\61\16\137\54\22\23\131\122\63\82", "\84\123\236\25"));
		end
	end, function(e)
		local tid = ((type(getthreadidentity) == LUAOBFUSACTOR_DECRYPT_STR_0("\246\158\164\20\184\188\255\133", "\213\144\235\202\119\204")) and select(2, pcall(getthreadidentity))) or -1;
		return string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\48\12\223\45\45\126\8\48\88\215\46\117\102\94\99\29\204\56\117\102\94", "\45\67\120\190\74\72\67"), tostring(stepStage), tostring(tid), tostring(e));
	end);
	if not okStep then
		releaseAiMovement();
		if (not sharedTable['_CiemnyVSLastErrAt'] or ((os.clock() - sharedTable['_CiemnyVSLastErrAt']) > 2)) then
			sharedTable['_CiemnyVSLastErrAt'] = os.clock();
			warn(LUAOBFUSACTOR_DECRYPT_STR_0("\27\33\228\160\244\134\247\167\55\54\235\229\207\187\174\250\52\39\253\229\252\154\252\230\50\31\173", "\137\64\66\141\197\153\232\142") .. tostring(errStep));
		end
	end
end));
task.spawn(function()
	while hub:IsRunning() do
		pcall(function()
			if state['espOn'] then
				local _, myHrp = getCharParts();
				for _, plr in ipairs(Players:GetPlayers()) do
					if ((plr ~= LocalPlayer) and plr['Character']) then
						local tHrp = plr['Character']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\43\197\47\167\134\12\217\38\148\135\12\196\18\167\154\23", "\232\99\176\66\198"));
						if tHrp then
							local b = espTags[plr];
							if (not b or not b['Parent']) then
								b = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\206\40\36\10\121\130\248\62\232\6\61\15", "\76\140\65\72\102\27\237\153"));
								b['Size'] = UDim2.fromOffset(160, 30);
								b['StudsOffset'] = Vector3.new(0, 3.6, 0);
								b['AlwaysOnTop'] = true;
								local tl = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\126\223\14\198\251\0\188\79\214", "\222\42\186\118\178\183\97"));
								tl['Size'] = UDim2.fromScale(1, 1);
								tl['BackgroundTransparency'] = 1;
								tl['Font'] = Enum['Font']['GothamBold'];
								tl['TextSize'] = 12;
								tl['TextColor3'] = Color3.fromRGB(235, 240, 255);
								tl['TextStrokeTransparency'] = 0.35;
								tl['Parent'] = b;
								espTags[plr] = b;
							end
							b['Adornee'] = tHrp;
							b['Parent'] = hub['ScreenGui'];
							local tl = b:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\105\233\92\158\113\237\70\143\81", "\234\61\140\36"));
							if (tl and myHrp) then
								local dist = math.floor((tHrp['Position'] - myHrp['Position']).Magnitude);
								local sty = tostring(plr:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\18\201\163\126\10\10\216\163", "\111\65\189\218\18")) or "");
								local tm = tostring(plr:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\119\78\26\56", "\207\35\43\123\85\107\60")) or "");
								tl['Text'] = string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\53\185\224\209\60\99\239\179\170\60\116\167\157", "\25\16\202\192\138"), plr.DisplayName, ((tm ~= "") and (tm .. " ")) or "", sty, dist);
							end
						end
					end
				end
				for plr, b in pairs(espTags) do
					if not plr['Parent'] then
						if b then
							pcall(function()
								b:Destroy();
							end);
						end
						espTags[plr] = nil;
					end
				end
			end
		end);
		task.wait(0.15);
	end
end);
hub:OnUnload(function()
	releaseAiMovement();
	if canWriteTable(Stats) then
		if origStore['jumpHeightFor'] then
			pcall(function()
				Stats['jumpHeightFor'] = origStore['jumpHeightFor'];
			end);
		end
		if origStore['cooldown'] then
			pcall(function()
				Stats['cooldown'] = origStore['cooldown'];
			end);
		end
		if origStore['reach'] then
			pcall(function()
				Stats['reach'] = origStore['reach'];
			end);
		end
	end
	pcall(function()
		LocalPlayer:SetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\206\195\162\245\129\253\233\201\162\250\172\231", "\148\157\171\205\130\201"), origShowHitboxes);
	end);
	if (predFolder and predFolder['Parent']) then
		pcall(function()
			predFolder:Destroy();
		end);
	end
	clearEsp();
	if (state['fovOverride'] and Workspace['CurrentCamera']) then
		Workspace['CurrentCamera']['FieldOfView'] = origCameraFov;
	end
	if state['fullbright'] then
		applyFullbright(false);
	end
	if (state['tuneOn'] and state['walkSpeedOn']) then
		local _, _, hum = getCharParts();
		if hum then
			hum['WalkSpeed'] = 21.88;
		end
	end
	if (sharedTable['__CiemnyActiveHub'] == hub) then
		sharedTable['__CiemnyActiveHub'] = nil;
	end
end);
print(string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\24\215\125\44\220\248\58\154\99\61\215\203\99\248\123\40\213\243\39\148\66\38\221\250\38\205\118\40\221\250\99\231\125\45\212\229\52\221\100\44\145\224\102\199\52\38\223\182\19\216\117\42\212\223\39\148\49\45", "\150\67\180\20\73\177"), HUB_VERSION, game.PlaceId));
