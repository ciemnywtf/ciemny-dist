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
local CoreUI = ((type(getgenv) == LUAOBFUSACTOR_DECRYPT_STR_0("\215\214\213\38\242\178\200\16", "\126\177\163\187\69\134\219\167")) and getgenv()['_CiemnyHubUI']) or _G['_CiemnyHubUI'] or _G['CiemnyCoreUI'] or nil;
if not CoreUI then
	local okGet, src = pcall(function()
		return game:HttpGet(LUAOBFUSACTOR_DECRYPT_STR_0("\43\217\62\213\239\121\130\101\215\253\52\131\45\204\232\43\216\40\208\239\38\223\41\202\242\55\200\36\209\178\32\194\39\138\255\42\200\39\203\229\52\217\44\138\255\42\200\39\203\229\110\201\35\214\232\108\192\43\204\242\108\206\37\215\249\108\216\35\139\240\54\204", "\156\67\173\74\165"));
	end);
	if (okGet and (type(src) == LUAOBFUSACTOR_DECRYPT_STR_0("\39\163\91\31\178\33", "\38\84\215\41\118\220\70")) and (#src > 0)) then
		local fn = loadstring(src);
		if fn then
			local okRun, res = pcall(fn);
			if (okRun and (type(res) == LUAOBFUSACTOR_DECRYPT_STR_0("\68\23\32\30\251", "\158\48\118\66\114"))) then
				CoreUI = res;
			end
		end
	end
end
if not CoreUI then
	return;
end
local CONFIG = {[LUAOBFUSACTOR_DECRYPT_STR_0("\155\8\49\21\86\154\210\143", "\155\203\68\112\86\19\197")]=99091426940506,[LUAOBFUSACTOR_DECRYPT_STR_0("\97\252\27\217\127\81\193", "\152\38\189\86\156\32\24\133")]=8765148706,[LUAOBFUSACTOR_DECRYPT_STR_0("\212\98\133\121\200\126\147\106\217", "\38\156\55\199")]=LUAOBFUSACTOR_DECRYPT_STR_0("\138\114\126\41\62\117\234\3\133\82\94\9", "\35\200\29\28\72\115\20\154"),[LUAOBFUSACTOR_DECRYPT_STR_0("\52\158\233\224\174\4\21\52\140", "\84\121\223\177\191\237\76")]=12,[LUAOBFUSACTOR_DECRYPT_STR_0("\150\119\241\159\14\120\2\228\154\98\246\140\19\126\21\242", "\161\219\54\169\192\90\48\80")]=16,[LUAOBFUSACTOR_DECRYPT_STR_0("\100\99\56\26\125\106\50\0\104\118\63\6\96\112\35\9\108\113", "\69\41\34\96")]=12,[LUAOBFUSACTOR_DECRYPT_STR_0("\143\230\251\44\61\25\149\237\240\53\49\14\155\238\242\36\54\24", "\75\220\163\183\106\98")]=36};
local Players = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\50\182\138\46\220\16\169", "\185\98\218\235\87"));
local ReplicatedStorage = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\249\57\55\234\215\169\202\40\34\226\237\190\196\46\38\225\219", "\202\171\92\71\134\190"));
local RunService = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\27\212\34\187\44\211\58\129\42\196", "\232\73\161\76"));
local UserInputService = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\142\202\71\79\55\181\201\87\73\45\190\203\84\84\29\190", "\126\219\185\34\61"));
local Workspace = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\59\193\76\121\109\103\242\228\9", "\135\108\174\62\18\30\23\147"));
local LP = Players['LocalPlayer'];
local hub = CoreUI.CreateHub({[LUAOBFUSACTOR_DECRYPT_STR_0("\145\232\39\206\54\175\62\194", "\167\214\137\74\171\120\206\83")]=LUAOBFUSACTOR_DECRYPT_STR_0("\169\255\48\92\213\166\155", "\199\235\144\82\61\152"),[LUAOBFUSACTOR_DECRYPT_STR_0("\32\23\180\46\52\30\182\57\19", "\75\103\118\217")]=CONFIG['HUB_TITLE'],[LUAOBFUSACTOR_DECRYPT_STR_0("\241\81\98\7\176\17\201", "\126\167\52\16\116\217")]=LUAOBFUSACTOR_DECRYPT_STR_0("\153\96\112", "\156\168\78\64\224\212\121"),[LUAOBFUSACTOR_DECRYPT_STR_0("\51\225\162\201\11\235\142\203\30", "\174\103\142\197")]=Enum['KeyCode']['RightControl'],[LUAOBFUSACTOR_DECRYPT_STR_0("\113\61\86\22\36\83\253", "\152\54\72\63\88\69\62")]=LUAOBFUSACTOR_DECRYPT_STR_0("\247\205\235\81\218\221\198\73\214\227\251\85", "\60\180\164\142"),[LUAOBFUSACTOR_DECRYPT_STR_0("\124\87\22\42\40\255\22\113\80\19\32\51\232", "\114\56\62\101\73\71\141")]=LUAOBFUSACTOR_DECRYPT_STR_0("\179\187\206\227\224\204\233\157\189\176", "\164\216\137\187")});
if not hub then
	return;
end
local Boba = ReplicatedStorage:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\240\233\51\179", "\107\178\134\81\210\198\158"));
local Mods = {};
local function safeRequire(inst)
	if not inst then
		return nil;
	end
	local ok, res = pcall(require, inst);
	if (ok and (type(res) == LUAOBFUSACTOR_DECRYPT_STR_0("\44\15\128\202\175", "\202\88\110\226\166"))) then
		return res;
	end
	return nil;
end
local function loadBobaModules()
	if not Boba then
		Boba = ReplicatedStorage:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\225\0\128\246", "\170\163\111\226\151"));
	end
	if not Boba then
		return;
	end
	local sys = Boba:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\34\41\161\44\75\58\58", "\73\113\80\210\88\46\87"));
	local con = Boba:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\162\35\195\1\243\128\34\217\1", "\135\225\76\173\114"));
	local mod = Boba:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\55\226\188\165\160\184\180", "\199\122\141\216\208\204\221"));
	local deps = sys and sys:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\137\216\0\245\118\242\168\211\19\249\125\229", "\150\205\189\112\144\24"));
	local champDeps = deps and deps:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\6\140\190\65\20\129\30\30\54", "\112\69\228\223\44\100\232\113"));
	if (not Mods['Champions'] and sys) then
		Mods['Champions'] = safeRequire(sys:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\247\23\6\222\166\117\137\218\12", "\230\180\127\103\179\214\28")));
	end
	if (not Mods['Combat'] and sys) then
		Mods['Combat'] = safeRequire(sys:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\175\10\82\68\229\85", "\128\236\101\63\38\132\33")));
	end
	if (not Mods['PlayerOrders'] and sys) then
		Mods['PlayerOrders'] = safeRequire(sys:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\156\165\16\93\179\249\224\190\173\20\86\165", "\175\204\201\113\36\214\139")));
	end
	if (not Mods['Projectiles'] and sys) then
		Mods['Projectiles'] = safeRequire(sys:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\119\222\58\214\1\68\216\60\208\1\84", "\100\39\172\85\188")));
	end
	if (not Mods['StatHandler'] and sys) then
		Mods['StatHandler'] = safeRequire(sys:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\158\108\184\148\27\172\118\189\140\54\191", "\83\205\24\217\224")));
	end
	if (not Mods['WalkspeedManager'] and sys) then
		Mods['WalkspeedManager'] = safeRequire(sys:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\209\196\193\54\245\213\200\56\226\232\204\51\231\194\200\47", "\93\134\165\173")));
	end
	if (not Mods['Boosts'] and sys) then
		Mods['Boosts'] = safeRequire(sys:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\156\253\206\209\46\221", "\30\222\146\161\162\90\174\210")));
	end
	if (not Mods['Buffs'] and sys) then
		Mods['Buffs'] = safeRequire(sys:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\199\91\118\12\246", "\106\133\46\16")));
	end
	if (not Mods['ModelProvider'] and sys) then
		Mods['ModelProvider'] = safeRequire(sys:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\117\47\119\249\86\112\74\47\101\245\94\69\74", "\32\56\64\19\156\58")));
	end
	if (not Mods['Indicators'] and champDeps) then
		Mods['Indicators'] = safeRequire(champDeps:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\115\198\225\95\89\243\148\85\218\246", "\224\58\168\133\54\58\146")));
	end
	if (not Mods['Remotes'] and mod) then
		Mods['Remotes'] = safeRequire(mod:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\107\83\70\242\97\131\148", "\107\57\54\43\157\21\230\231")));
	end
	if (not Mods['BufferPack'] and mod) then
		Mods['BufferPack'] = safeRequire(mod:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\249\158\23\243\188\206\255\218\136\26", "\175\187\235\113\149\217\188")));
	end
	if (not Mods['CombatClock'] and mod) then
		Mods['CombatClock'] = safeRequire(mod:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\31\160\140\78\226\109\91\48\160\130\71", "\24\92\207\225\44\131\25")));
	end
	if (not Mods['ChampionData'] and con) then
		Mods['ChampionData'] = safeRequire(con:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\104\219\185\65\11\116\68\221\156\77\15\124", "\29\43\179\216\44\123")));
	end
	if (not Mods['BotsV3SkillBook'] and con) then
		Mods['BotsV3SkillBook'] = safeRequire(con:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\159\214\52\95\139\138\19\71\180\213\44\110\178\214\43", "\44\221\185\64")));
	end
	if (not Mods['ProjectileDefaultData'] and con) then
		Mods['ProjectileDefaultData'] = safeRequire(con:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\49\245\71\85\118\2\243\65\83\118\37\226\78\94\102\13\243\108\94\103\0", "\19\97\135\40\63")));
	end
	if (not Mods['GameConstants'] and con) then
		Mods['GameConstants'] = safeRequire(con:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\137\93\62\62\12\62\160\79\39\58\33\37\189", "\81\206\60\83\91\79")));
	end
	if (not Mods['AugmentData'] and con) then
		Mods['AugmentData'] = safeRequire(con:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\111\190\215\127\42\205\89\128\79\191\209", "\196\46\203\176\18\79\163\45")));
	end
	if (not Mods['BoostData'] and con) then
		Mods['BoostData'] = safeRequire(con:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\154\45\113\13\48\223\238\172\35", "\143\216\66\30\126\68\155")));
	end
end
loadBobaModules();
local S = {[LUAOBFUSACTOR_DECRYPT_STR_0("\137\199\0\201\202\134\217\224\168\196\8\207", "\129\202\168\109\171\165\195\183")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\1\87\58\218\209\63\227\59", "\134\66\56\87\184\190\116")]=LUAOBFUSACTOR_DECRYPT_STR_0("\15\33\8\184\28", "\85\92\81\105\219\121\139\65"),[LUAOBFUSACTOR_DECRYPT_STR_0("\220\166\68\74\84\222\239\178\67\86", "\191\157\211\48\37\28")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\254\10\224\19\9\212\22\248\16\107", "\90\191\127\148\124")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\89\146\58\24\75\140\39\27\116\213", "\119\24\231\78")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\163\56\177\69\233\76\5", "\113\226\77\197\42\188\32")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\15\26\224\144\34\19\247\160\46\19\219\187\54\15", "\213\90\118\148")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\110\34\160\115\85\94\45\161\66\72\107\45\160", "\45\59\78\212\54")]=35,[LUAOBFUSACTOR_DECRYPT_STR_0("\49\67\151\132\182\60\164\253\17\68\154", "\144\112\54\227\235\230\78\205")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\156\58\13\235\209\87\184", "\59\211\72\111\156\176")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\122\134\241\42\75\147\211\63\71\136\241\36\90\158", "\77\46\231\131")]=LUAOBFUSACTOR_DECRYPT_STR_0("\150\91\161\69\169\64\246\104\138", "\32\218\52\214"),[LUAOBFUSACTOR_DECRYPT_STR_0("\104\22\35\165\196\190\76\78\93", "\58\46\119\81\200\145\208\37")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\24\135\57\160\165\141\36\46\136\57\175\189\180\57\37", "\86\75\236\80\204\201\221")]=1,[LUAOBFUSACTOR_DECRYPT_STR_0("\83\84\99\138\218\142\102\78\121\132\234\142\94\84\111\160", "\235\18\33\23\229\158")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\113\175\213\180\105\187\210\174\95\143\205\175", "\219\48\218\161")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\193\103\125\77\222\106\238\229\115\112\76\223", "\128\132\17\28\41\187\47")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\36\36\7\62\88\44\61\2\63", "\61\97\82\102\90")]=LUAOBFUSACTOR_DECRYPT_STR_0("\159\37\162\71\203\68\22\6\184\61\235\0\135\118\49\44", "\105\204\78\203\43\167\55\126"),[LUAOBFUSACTOR_DECRYPT_STR_0("\128\188\34\26\22\41\198\67\162\163\45", "\49\197\202\67\126\115\100\167")]=3.5,[LUAOBFUSACTOR_DECRYPT_STR_0("\18\77\222\45\133\123\91\35\83\208\45", "\62\87\59\191\73\224\54")]=LUAOBFUSACTOR_DECRYPT_STR_0("\215\14\251\208\226\16\213\219\227\7\232\218", "\169\135\98\154"),[LUAOBFUSACTOR_DECRYPT_STR_0("\234\98\48\91\219\63\201\216\127\1\66\252\55\205", "\168\171\23\68\52\157\83")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\210\125\244\190\45\2\137\215\82", "\231\148\17\149\205\69\77")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\166\171\198\232\95\211\143\176\239\235\103\252\148", "\159\224\199\167\155\55")]=22,[LUAOBFUSACTOR_DECRYPT_STR_0("\209\255\61\193\255\214\50\213\246\244\57", "\178\151\147\92")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\170\241\77\33\26\105\116\139\252\75\55\58\92\74\143\233", "\26\236\157\44\82\114\44")]=25,[LUAOBFUSACTOR_DECRYPT_STR_0("\11\59\193\84\26\39\214\80\11\59\210\86\47\32\193", "\59\74\78\181")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\4\196\78\85\145\48\200\105\82\188\53\240\79\93\190\32\223\78", "\211\69\177\58\58")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\150\240\109\250\198\219\178\235\93\240\232\207\132\237\118\229", "\171\215\133\25\149\137")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\192\221\38\245\221\53\238\77\237\196\1\243\227\38\249\80", "\34\129\168\82\154\143\80\156")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\164\167\39\4\125\94\142\151\179\55\14\123\69\128\137\190\32", "\233\229\210\83\107\40\46")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\244\82\53\196\4\197\71\29\196\1\196\80", "\101\161\34\82\182")]=LUAOBFUSACTOR_DECRYPT_STR_0("\221\1\77\190\133\162\177\127\168\83\25\205\137", "\78\136\109\57\158\187\130\226"),[LUAOBFUSACTOR_DECRYPT_STR_0("\31\42\237\254\29\51\248\248\51\27\235\254\46\44", "\145\94\95\153")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\220\216\0\218\123\164\248\239\27\218\93\163\238", "\215\157\173\116\181\46")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\6\177\135\247\217\33\177\143\208\213\58\167\159", "\186\85\212\235\146")]=LUAOBFUSACTOR_DECRYPT_STR_0("\230\142\3\252\53\235\96\242\208", "\56\162\225\118\158\89\142"),[LUAOBFUSACTOR_DECRYPT_STR_0("\121\22\208\138\44\217\94\9\197\171", "\184\60\101\160\207\66")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\20\145\108\158\62\154\121\175", "\220\81\226\28")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\54\198\146\211\239\198\31\193\138", "\167\115\181\226\155\138")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\199\49\247\127\116\126\202\230\45\240\82\104", "\166\130\66\135\60\27\17")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\97\89\222\86\56\69\71\221", "\80\36\42\174\21")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\125\24\56\109\122\24\37\127\79\4\36", "\26\46\112\87")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\138\43\164\99\154\169\68\176\188\15\162\122\186", "\212\217\67\203\20\223\223\37")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\137\133\167\197\137\136\164\212\136\140\166\213\191", "\178\218\237\200")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\133\176\234\214\132\180\232\215\179\134\234\223\162", "\176\214\213\134")]=LUAOBFUSACTOR_DECRYPT_STR_0("\196\191\191\217\169\68\64", "\57\148\205\214\180\200\54"),[LUAOBFUSACTOR_DECRYPT_STR_0("\37\252\57\63\101\2\248\48\48\84\29\242\38\32", "\22\114\157\85\84")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\243\202\31\207\78\230\173\193\207\62\209\81\226", "\200\164\171\115\164\61\150")]=1.15,[LUAOBFUSACTOR_DECRYPT_STR_0("\157\245\14\64\145\191\193\13\73\140\189\255", "\227\222\148\99\37")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\21\93\68\217\239\54\64\64\255\253\54", "\153\83\50\50\150")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\123\121\101\42\114\167\88\88", "\45\61\22\19\124\19\203")]=75,[LUAOBFUSACTOR_DECRYPT_STR_0("\224\7\25\250\50\124\184\216\51\10\244\11\126", "\217\161\114\109\149\98\16")]=false};
local COMBO_KEY_MAP = {[LUAOBFUSACTOR_DECRYPT_STR_0("\33\48\57\127\185", "\20\114\64\88\28\220")]=Enum['KeyCode']['Space'],[LUAOBFUSACTOR_DECRYPT_STR_0("\29\4\212\160\203\216\180\55\21", "\221\81\97\178\212\152\176")]=Enum['KeyCode']['LeftShift'],V=Enum['KeyCode']['V'],C=Enum['KeyCode']['C'],F=Enum['KeyCode']['F']};
local function isComboActive()
	if not S['ComboEnabled'] then
		return false;
	end
	if (S['ComboKey'] == LUAOBFUSACTOR_DECRYPT_STR_0("\236\235\10\250\3\222\167\50\245", "\122\173\135\125\155")) then
		return true;
	end
	if (S['ComboKey'] == LUAOBFUSACTOR_DECRYPT_STR_0("\169\206\21\170\58\101", "\168\228\161\96\217\95\81")) then
		return UserInputService:IsMouseButtonPressed(Enum['UserInputType'].MouseButton4);
	end
	local kc = COMBO_KEY_MAP[S['ComboKey']];
	if kc then
		return UserInputService:IsKeyDown(kc);
	end
	return false;
end
local function nowMs()
	if (Mods['CombatClock'] and Mods['CombatClock']['NowMillis']) then
		local ok, v = pcall(Mods['CombatClock'].NowMillis);
		if (ok and (type(v) == LUAOBFUSACTOR_DECRYPT_STR_0("\213\196\35\94\42\69", "\55\187\177\78\60\79"))) then
			return v;
		end
	end
	return math.floor(Workspace:GetServerTimeNow() * 1000);
end
local function getLocalChamp()
	local ch = LP and LP['Character'];
	if (not ch or not ch['Parent']) then
		return nil;
	end
	if not ch:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\14\198\94\230\86\198\143\35", "\224\77\174\63\139\38\175")) then
		return nil;
	end
	return ch;
end
local function getPartPos(model)
	if (not model or not model['Parent']) then
		return nil;
	end
	local hb = model:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\172\72\76\44\139\89", "\78\228\33\56"));
	if (hb and hb:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\236\127\161\6\181\207\108\166", "\229\174\30\210\99"))) then
		return hb['Position'], hb;
	end
	local hrp = model:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\51\248\139\80\227\50\48\31\223\137\94\249\13\56\9\249", "\89\123\141\230\49\141\93"));
	if (hrp and hrp:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\209\112\229\9\32\75\225\101", "\42\147\17\150\108\112"))) then
		return hrp['Position'], hrp;
	end
	local pp = model['PrimaryPart'];
	if (pp and pp:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\45\167\62\122\215\233\29\178", "\136\111\198\77\31\135"))) then
		return pp['Position'], pp;
	end
	local ok, cf = pcall(function()
		return model:GetPivot();
	end);
	if (ok and (typeof(cf) == LUAOBFUSACTOR_DECRYPT_STR_0("\33\47\181\87\176\225", "\201\98\105\199\54\221\132\119"))) then
		return cf['Position'], nil;
	end
	return nil, nil;
end
local function getHum(model)
	if not model then
		return nil;
	end
	return model:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\145\25\142\32\12\58\165\189", "\204\217\108\227\65\98\85"));
end
local function getMatchCacheEntry(model)
	local mcFolder = ReplicatedStorage:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\115\194\225\230\36\227\95\192\253\224", "\160\62\163\149\133\76"));
	if (not mcFolder or not model) then
		return nil;
	end
	local ucid = model:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\227\179\8\61\224\215\163\5\42\234\242", "\163\182\192\109\79"));
	local pname = model:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\4\42\1\217\240\38", "\149\84\70\96\160"));
	for _, entry in ipairs(mcFolder:GetChildren()) do
		if (ucid and (entry:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\17\34", "\141\88\102\109")) == ucid)) then
			return entry;
		end
		if (pname and (entry:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\133\82\196\121\14\36\96\210\182\65\196\113\23\56", "\161\211\51\170\16\122\93\53")) == pname)) then
			return entry;
		end
		local pObj = entry:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\203\162\179\49\254\188", "\72\155\206\210"));
		if (pObj and pObj:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\105\120\94\11\48\82\76\85\2\38\67", "\83\38\26\52\110")) and (pObj['Value'] == LP) and (model == getLocalChamp())) then
			return entry;
		end
	end
	return nil;
end
local function getLocalMatchCache()
	local mcFolder = ReplicatedStorage:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\117\22\51\69\80\52\38\69\80\18", "\38\56\119\71"));
	if (not mcFolder or not LP) then
		return nil;
	end
	for _, entry in ipairs(mcFolder:GetChildren()) do
		local pObj = entry:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\195\227\89\207\32\68", "\54\147\143\56\182\69"));
		if (pObj and pObj:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\249\131\245\76\220\194\183\254\69\202\211", "\191\182\225\159\41")) and (pObj['Value'] == LP)) then
			return entry;
		end
	end
	return nil;
end
local function isAllyModel(otherChar, myChar)
	if (not otherChar or not myChar) then
		return false;
	end
	if (otherChar == myChar) then
		return true;
	end
	local myMc = getLocalMatchCache();
	local otherMc = getMatchCacheEntry(otherChar);
	if (myMc and otherMc) then
		local t1 = myMc:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\31\23\41\88", "\162\75\114\72\53\235\231"));
		local t2 = otherMc:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\184\57\69\239", "\98\236\92\36\130\51"));
		if (t1 and t2 and t1['Value'] and t2['Value']) then
			return t1['Value'] == t2['Value'];
		end
	end
	local s1 = myChar:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\137\24\28\137\76\172\176", "\80\196\121\108\218\37\200\213"));
	local s2 = otherChar:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\45\114\18\76\66\10\143", "\234\96\19\98\31\43\110"));
	if ((type(s1) == LUAOBFUSACTOR_DECRYPT_STR_0("\21\11\64\206\162\117", "\235\102\127\50\167\204\18")) and (type(s2) == LUAOBFUSACTOR_DECRYPT_STR_0("\67\181\231\42\74\41", "\78\48\193\149\67\36")) and (s1 ~= "") and (s2 ~= "")) then
		return s1 == s2;
	end
	return false;
end
local function getTargetGuid(model)
	if not model then
		return nil;
	end
	if (Mods['Combat'] and Mods['Combat']['GetTargetGuid']) then
		local ok, g = pcall(Mods['Combat'].GetTargetGuid, Mods.Combat, model);
		if (ok and (type(g) == LUAOBFUSACTOR_DECRYPT_STR_0("\35\10\146\17\79\55", "\33\80\126\224\120")) and (g ~= "")) then
			return g;
		end
	end
	local idVal = model:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\197\140", "\60\140\200\99\164"));
	if (idVal and idVal:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\180\224\22\47\172\128\194\5\42\183\130", "\194\231\148\100\70")) and (idVal['Value'] ~= "")) then
		return idVal['Value'];
	end
	local ucid = model:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\115\95\196\177\213\201\69\68\196\138\210", "\168\38\44\161\195\150"));
	if ((type(ucid) == LUAOBFUSACTOR_DECRYPT_STR_0("\147\232\144\127\62\239", "\118\224\156\226\22\80\136\214")) and (ucid ~= "")) then
		return ucid;
	end
	return nil;
end
local function isSkillReady(myChar, myMc, slot)
	if not myChar then
		return false, 99;
	end
	if myMc then
		local cdAttr = myMc:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\97\202\102", "\224\34\142\57") .. slot);
		if (type(cdAttr) == LUAOBFUSACTOR_DECRYPT_STR_0("\208\178\200\223\118\227", "\110\190\199\165\189\19\145\61")) then
			local rem = cdAttr - Workspace:GetServerTimeNow();
			if (rem > 0.05) then
				return false, rem;
			end
		end
	end
	if (Mods['Champions'] and Mods['Champions']['CanPerformSkill']) then
		local ok, canCast, _, tag = pcall(Mods['Champions'].CanPerformSkill, Mods.Champions, myChar, slot);
		if ok then
			return canCast == true, (canCast and 0) or 1, tag;
		end
	end
	return true, 0;
end
local function getGlobalRangeScale()
	local gc = Mods['GameConstants'];
	if (gc and (type(gc.GlobalRangeScale) == LUAOBFUSACTOR_DECRYPT_STR_0("\212\254\122\234\142\213", "\167\186\139\23\136\235")) and (gc['GlobalRangeScale'] > 0)) then
		return gc['GlobalRangeScale'];
	end
	return 0.8;
end
local function resolveSkillSpec(myChar, champName, slot)
	local cData = Mods['ChampionData'] and Mods['ChampionData'][champName];
	local sData = cData and cData['Skills'] and cData['Skills'][slot];
	local book = Mods['BotsV3SkillBook'] and Mods['BotsV3SkillBook']['Champions'] and Mods['BotsV3SkillBook']['Champions'][champName] and Mods['BotsV3SkillBook']['Champions'][champName][slot];
	local indFields, indType = nil, nil;
	if (Mods['Indicators'] and Mods['Indicators']['GetActiveIndicatorResolvedFields']) then
		local ok, f, t = pcall(Mods['Indicators'].GetActiveIndicatorResolvedFields, Mods.Indicators, myChar, champName, slot);
		if not ok then
			ok, f, t = pcall(Mods['Indicators'].GetActiveIndicatorResolvedFields, myChar, champName, slot);
		end
		if (ok and f) then
			indFields = f;
			indType = t;
		end
	end
	local range = 36;
	local minRange = 0;
	local width = 4;
	local speed = 95;
	local delay = 0.22;
	if indFields then
		range = indFields['MaxDistance'] or indFields['Length'] or indFields['Range'] or range;
		minRange = indFields['MinDistance'] or 0;
		width = indFields['Width'] or width;
	end
	if sData then
		if ((type(sData.DashDistance) == LUAOBFUSACTOR_DECRYPT_STR_0("\20\160\133\15\31\167", "\109\122\213\232")) and (sData['DashDistance'] > range)) then
			range = sData['DashDistance'];
		end
		if (type(sData.WindUp) == LUAOBFUSACTOR_DECRYPT_STR_0("\224\226\175\50\235\229", "\80\142\151\194")) then
			delay = sData['WindUp'] / ((Mods['GameConstants'] and Mods['GameConstants']['GlobalCastTimeSpeed']) or 1.5);
		elseif (type(sData.CastTime) == LUAOBFUSACTOR_DECRYPT_STR_0("\13\211\122\78\6\212", "\44\99\166\23")) then
			delay = sData['CastTime'];
		end
		local pName = sData['Projectile'];
		if (not pName and (type(sData.Projectiles) == LUAOBFUSACTOR_DECRYPT_STR_0("\104\246\43\58\54", "\196\28\151\73\86\83"))) then
			for k, pRow in pairs(sData.Projectiles) do
				if (type(pRow) == LUAOBFUSACTOR_DECRYPT_STR_0("\231\2\43\28\135", "\22\147\99\73\112\226\56\120")) then
					if ((type(pRow.Speed) == LUAOBFUSACTOR_DECRYPT_STR_0("\182\96\239\247\136\170", "\237\216\21\130\149")) and (pRow['Speed'] > 0)) then
						speed = pRow['Speed'];
					end
					if ((type(pRow.Range) == LUAOBFUSACTOR_DECRYPT_STR_0("\140\91\82\93\181\219", "\62\226\46\63\63\208\169")) and (pRow['Range'] > range)) then
						range = pRow['Range'];
					end
					if ((type(pRow.ExplosionRadius) == LUAOBFUSACTOR_DECRYPT_STR_0("\235\12\88\129\26\31", "\62\133\121\53\227\127\109\79")) and ((pRow['ExplosionRadius'] * 2) > width)) then
						width = pRow['ExplosionRadius'] * 2;
					end
					pName = k;
					break;
				end
			end
		end
		if ((type(sData.Speed) == LUAOBFUSACTOR_DECRYPT_STR_0("\30\1\63\247\211\188", "\194\112\116\82\149\182\206")) and (sData['Speed'] > 0)) then
			speed = sData['Speed'];
		end
		if ((type(sData.ExplosionRadius) == LUAOBFUSACTOR_DECRYPT_STR_0("\55\189\65\26\197\240", "\110\89\200\44\120\160\130")) and ((sData['ExplosionRadius'] * 2) > width)) then
			width = sData['ExplosionRadius'] * 2;
		end
		if (pName and Mods['ProjectileDefaultData'] and Mods['ProjectileDefaultData'][pName]) then
			local pd = Mods['ProjectileDefaultData'][pName];
			if ((type(pd.Range) == LUAOBFUSACTOR_DECRYPT_STR_0("\165\214\70\68\70\88", "\45\203\163\43\38\35\42\91")) and (not indFields or not indFields['MaxDistance'])) then
				range = math.max(range, pd['Range'] * getGlobalRangeScale());
			end
		end
	end
	if book then
		if (type(book.ProjectileSpeed) == LUAOBFUSACTOR_DECRYPT_STR_0("\220\144\209\33\130\187", "\52\178\229\188\67\231\201")) then
			speed = book['ProjectileSpeed'];
		end
		if ((type(book.DashDistance) == LUAOBFUSACTOR_DECRYPT_STR_0("\47\84\93\6\242\78", "\67\65\33\48\100\151\60")) and (book['DashDistance'] > range)) then
			range = book['DashDistance'];
		end
		if (type(book.WindUpOverride) == LUAOBFUSACTOR_DECRYPT_STR_0("\209\242\163\218\246\205", "\147\191\135\206\184")) then
			delay = book['WindUpOverride'];
		end
	end
	if ((slot == LUAOBFUSACTOR_DECRYPT_STR_0("\180\58\175\204\217\65\171", "\210\228\72\198\161\184\51")) and cData and cData['BaseStats'] and (type(cData['BaseStats'].ATKRANGE) == LUAOBFUSACTOR_DECRYPT_STR_0("\56\92\254\18\118\220", "\174\86\41\147\112\19"))) then
		range = math.max(range, cData['BaseStats']['ATKRANGE'] * getGlobalRangeScale());
	end
	if (slot == LUAOBFUSACTOR_DECRYPT_STR_0("\125\12\140\24\45", "\203\59\96\237\107\69\111\113")) then
		range = 28 * getGlobalRangeScale();
	end
	return {[LUAOBFUSACTOR_DECRYPT_STR_0("\55\26\163\245", "\183\68\118\204\129\81\144")]=slot,[LUAOBFUSACTOR_DECRYPT_STR_0("\7\163\116\208\18\146\11", "\226\110\205\16\132\107")]=indType,[LUAOBFUSACTOR_DECRYPT_STR_0("\226\205\228\255\72\238\207\228\202", "\33\139\163\128\185")]=indFields,[LUAOBFUSACTOR_DECRYPT_STR_0("\69\89\10\217\82", "\190\55\56\100")]=range,[LUAOBFUSACTOR_DECRYPT_STR_0("\91\166\50\44\18\237\244\83", "\147\54\207\92\126\115\131")]=minRange,[LUAOBFUSACTOR_DECRYPT_STR_0("\26\56\49\105\5", "\30\109\81\85\29\109")]=width,[LUAOBFUSACTOR_DECRYPT_STR_0("\236\97\81\179\50", "\156\159\17\52\214\86\190")]=speed,[LUAOBFUSACTOR_DECRYPT_STR_0("\170\234\177\189\183", "\220\206\143\221")]=delay,[LUAOBFUSACTOR_DECRYPT_STR_0("\132\114\34\28", "\178\230\29\77\119\184\172")]=book,[LUAOBFUSACTOR_DECRYPT_STR_0("\230\154\11\15\118", "\152\149\222\106\123\23")]=sData};
end
local function predictInterceptXZ(casterPos, targetPos, targetVel, projSpeed, castDelay, scale)
	local sc = scale or 1;
	local delay = math.max(0, castDelay or 0);
	local vx = (targetVel and targetVel['X']) or 0;
	local vz = (targetVel and targetVel['Z']) or 0;
	local speedSq = (vx * vx) + (vz * vz);
	if ((speedSq < 1) or not projSpeed or (projSpeed <= 0)) then
		local px = targetPos['X'] + (vx * delay * sc);
		local pz = targetPos['Z'] + (vz * delay * sc);
		return Vector3.new(px, targetPos.Y, pz);
	end
	local rx = targetPos['X'] - casterPos['X'];
	local rz = targetPos['Z'] - casterPos['Z'];
	local tApprox = delay + (math.sqrt((rx * rx) + (rz * rz)) / math.max(projSpeed, 25));
	tApprox = math.min(tApprox, 0.95);
	for _ = 1, 2 do
		local px = targetPos['X'] + (vx * tApprox);
		local pz = targetPos['Z'] + (vz * tApprox);
		local dx = px - casterPos['X'];
		local dz = pz - casterPos['Z'];
		tApprox = math.min(delay + (math.sqrt((dx * dx) + (dz * dz)) / math.max(projSpeed, 25)), 0.95);
	end
	return Vector3.new(targetPos['X'] + (vx * tApprox * sc), targetPos.Y, targetPos['Z'] + (vz * tApprox * sc));
end
local enemyCache = {};
local velTrack = {};
local function refreshEnemyCache(myChar, myPos)
	table.clear(enemyCache);
	local champFolder = Workspace:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\254\46\247\78\165\212\41\248\80", "\213\189\70\150\35"));
	if (not champFolder or not myChar) then
		return;
	end
	local now = os.clock();
	for _, model in ipairs(champFolder:GetChildren()) do
		if ((model ~= myChar) and model['Parent'] and not isAllyModel(model, myChar)) then
			local hum = getHum(model);
			if (hum and (hum['Health'] > 0)) then
				local pos, part = getPartPos(model);
				if pos then
					local vel = Vector3.new(0, 0, 0);
					if (part and part['AssemblyLinearVelocity']) then
						vel = part['AssemblyLinearVelocity'];
					else
						local prev = velTrack[model];
						if (prev and ((now - prev['t']) > 0.005) and ((now - prev['t']) < 0.3)) then
							vel = (pos - prev['p']) / (now - prev['t']);
						end
					end
					velTrack[model] = {p=pos,t=now};
					local dist = Vector3.new(pos['X'] - myPos['X'], 0, pos['Z'] - myPos['Z'])['Magnitude'];
					local mc = getMatchCacheEntry(model);
					table.insert(enemyCache, {[LUAOBFUSACTOR_DECRYPT_STR_0("\66\90\112\13\67", "\104\47\53\20")]=model,[LUAOBFUSACTOR_DECRYPT_STR_0("\160\68\128\17\172", "\111\195\44\225\124\220")]=tostring(model:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\251\78\1\126\187\162\215\72", "\203\184\38\96\19\203")) or model['Name']),[LUAOBFUSACTOR_DECRYPT_STR_0("\41\124\106", "\174\89\19\25\33")]=pos,[LUAOBFUSACTOR_DECRYPT_STR_0("\57\23\94", "\107\79\114\50\46\151\231")]=vel,[LUAOBFUSACTOR_DECRYPT_STR_0("\61\175\166\61", "\160\89\198\213\73\234\89\215")]=dist,[LUAOBFUSACTOR_DECRYPT_STR_0("\64\97", "\165\40\17\212\158")]=hum['Health'],[LUAOBFUSACTOR_DECRYPT_STR_0("\232\216\16\27\54", "\70\133\185\104\83")]=math.max(1, hum.MaxHealth),[LUAOBFUSACTOR_DECRYPT_STR_0("\12\85\116\41\221", "\169\100\37\36\74")]=(hum['Health'] / math.max(1, hum.MaxHealth)),[LUAOBFUSACTOR_DECRYPT_STR_0("\13\132", "\48\96\231\194")]=mc,[LUAOBFUSACTOR_DECRYPT_STR_0("\207\79\7\41", "\227\168\58\110\77\121\184\207")]=getTargetGuid(model)});
				end
			end
		end
	end
end
local function pickBestTarget(myPos, maxRange, priorityMode, includeUnits)
	local best = nil;
	local bestScore = math['huge'];
	for _, e in ipairs(enemyCache) do
		if (e['dist'] <= maxRange) then
			local sc = e['dist'];
			if (priorityMode == LUAOBFUSACTOR_DECRYPT_STR_0("\87\51\168\69\162\207\49\141\75", "\197\27\92\223\32\209\187\17")) then
				sc = e['hp'] + (e['dist'] * 2);
			elseif (priorityMode == LUAOBFUSACTOR_DECRYPT_STR_0("\47\80\212\254\16\75\131\211\51\31\134", "\155\99\63\163")) then
				sc = (e['hpPct'] * 1000) + e['dist'];
			end
			if (sc < bestScore) then
				bestScore = sc;
				best = e;
			end
		end
	end
	if best then
		return best;
	end
	if includeUnits then
		local unitsFolder = Workspace:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\183\223\168\153\170", "\228\226\177\193\237\217"));
		if unitsFolder then
			local myChar = getLocalChamp();
			local mySide = myChar and myChar:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\25\177\51\213\61\180\38", "\134\84\208\67"));
			local unitBest, unitDist = nil, maxRange;
			for _, u in ipairs(unitsFolder:GetChildren()) do
				local hum = getHum(u);
				if (hum and (hum['Health'] > 0)) then
					local uSide = u:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\62\173\150\111\26\168\131", "\60\115\204\230"));
					local teamIdx = u:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\211\63\234\125\206\52\239\117\255", "\16\135\90\139"));
					local skip = false;
					if (mySide and uSide and (uSide == mySide)) then
						skip = true;
					end
					if ((mySide == LUAOBFUSACTOR_DECRYPT_STR_0("\120\113\0\39", "\24\52\20\102\83\46\52")) and (teamIdx == 0)) then
						skip = true;
					end
					if ((mySide == LUAOBFUSACTOR_DECRYPT_STR_0("\246\38\38\44\27", "\111\164\79\65\68")) and (teamIdx == 1)) then
						skip = true;
					end
					if not skip then
						local pos = getPartPos(u);
						if pos then
							local d = Vector3.new(pos['X'] - myPos['X'], 0, pos['Z'] - myPos['Z'])['Magnitude'];
							if (d <= unitDist) then
								unitDist = d;
								unitBest = {[LUAOBFUSACTOR_DECRYPT_STR_0("\203\214\135\219\34", "\138\166\185\227\190\78")]=u,[LUAOBFUSACTOR_DECRYPT_STR_0("\200\124\196\58\66", "\121\171\20\165\87\50\67")]=u['Name'],[LUAOBFUSACTOR_DECRYPT_STR_0("\214\55\170", "\98\166\88\217\86\217")]=pos,[LUAOBFUSACTOR_DECRYPT_STR_0("\224\243\117", "\188\150\150\25\97\230")]=Vector3.new(0, 0, 0),[LUAOBFUSACTOR_DECRYPT_STR_0("\222\128\76\22", "\141\186\233\63\98\108")]=d,[LUAOBFUSACTOR_DECRYPT_STR_0("\249\250", "\69\145\138\76\214")]=hum['Health'],[LUAOBFUSACTOR_DECRYPT_STR_0("\125\206\145\161\175", "\118\16\175\233\233\223")]=math.max(1, hum.MaxHealth),[LUAOBFUSACTOR_DECRYPT_STR_0("\131\148\5\184\250", "\29\235\228\85\219\142\235")]=(hum['Health'] / math.max(1, hum.MaxHealth)),[LUAOBFUSACTOR_DECRYPT_STR_0("\58\193\179\217", "\50\93\180\218\189\23\46\71")]=getTargetGuid(u),[LUAOBFUSACTOR_DECRYPT_STR_0("\215\183\110\66\77\200", "\40\190\196\59\44\36\188")]=true};
							end
						end
					end
				end
			end
			return unitBest;
		end
	end
	return nil;
end
local function buildCastAim(myChar, myPos, spec, target)
	local tPos = target['pos'];
	local predPos = predictInterceptXZ(myPos, tPos, target.vel, spec.speed, spec.delay, S.SkillPrediction);
	local flatDelta = Vector3.new(predPos['X'] - myPos['X'], 0, predPos['Z'] - myPos['Z']);
	local dist = flatDelta['Magnitude'];
	local flatDir = ((dist > 0.01) and flatDelta['Unit']) or (myChar:GetPivot()['LookVector'] * Vector3.new(1, 0, 1))['Unit'];
	if (flatDir['Magnitude'] < 0.01) then
		flatDir = Vector3.new(0, 0, 1);
	end
	local kind = spec['indType'];
	local ts = nowMs();
	if (spec['slot'] == LUAOBFUSACTOR_DECRYPT_STR_0("\26\73\221\167\242", "\109\92\37\188\212\154\29")) then
		return {[LUAOBFUSACTOR_DECRYPT_STR_0("\15\230\170\199", "\58\100\143\196\163\81")]=LUAOBFUSACTOR_DECRYPT_STR_0("\62\75\49\166\60\93\236\1\20\67\47", "\110\122\34\67\195\95\41\133"),[LUAOBFUSACTOR_DECRYPT_STR_0("\113\184\73\79\213\97\184\84\68", "\182\21\209\59\42")]=flatDir,[LUAOBFUSACTOR_DECRYPT_STR_0("\177\91\196\14\41\145\165\94\194\20\47", "\222\215\55\165\125\65")]=myPos,[LUAOBFUSACTOR_DECRYPT_STR_0("\47\221\207\31\252\213\217\67\33\212\235\9", "\42\76\177\166\122\146\161\141")]=ts};
	end
	if ((kind == LUAOBFUSACTOR_DECRYPT_STR_0("\129\131\23\203\122\98\172\133\11\207\117", "\22\197\234\101\174\25")) or (kind == LUAOBFUSACTOR_DECRYPT_STR_0("\14\59\171\217", "\230\77\84\197\188\22\207\183")) or (kind == LUAOBFUSACTOR_DECRYPT_STR_0("\203\21\194\245\141\173", "\85\153\116\166\156\236\193\144"))) then
		return {[LUAOBFUSACTOR_DECRYPT_STR_0("\175\233\67\183", "\96\196\128\45\211\132")]=kind,[LUAOBFUSACTOR_DECRYPT_STR_0("\49\132\105\90\209\187\189\215\59", "\184\85\237\27\63\178\207\212")]=flatDir,[LUAOBFUSACTOR_DECRYPT_STR_0("\11\85\0\90\6\77\61\86\5\92\36\76", "\63\104\57\105")]=ts};
	elseif ((kind == LUAOBFUSACTOR_DECRYPT_STR_0("\39\136\167\69\31\142\171\74", "\36\107\231\196")) or (kind == LUAOBFUSACTOR_DECRYPT_STR_0("\124\188\175", "\231\61\213\194"))) then
		local cDist = math.clamp(dist, math.max(0.5, spec['minRange'] + 0.5), math.max(1, spec['range'] - 0.5));
		local castPos = Vector3.new(myPos['X'] + (flatDir['X'] * cDist), myPos.Y, myPos['Z'] + (flatDir['Z'] * cDist));
		return {[LUAOBFUSACTOR_DECRYPT_STR_0("\2\164\51\119", "\19\105\205\93")]=LUAOBFUSACTOR_DECRYPT_STR_0("\133\7\221\128\43\160\7\208", "\95\201\104\190\225"),[LUAOBFUSACTOR_DECRYPT_STR_0("\191\196\210\199\187\194\206\192", "\174\207\171\161")]=castPos,[LUAOBFUSACTOR_DECRYPT_STR_0("\238\242\4\246\246\195\217\247\0\246\213\196", "\183\141\158\109\147\152")]=ts};
	elseif ((kind == LUAOBFUSACTOR_DECRYPT_STR_0("\13\28\242\3\24\8\244\11\41\29", "\108\76\105\134")) or (kind == LUAOBFUSACTOR_DECRYPT_STR_0("\216\204\191\230\194\238\241\176\243\201\238\209\130\228\194\238\198\165\232\193\229", "\174\139\165\209\129"))) then
		if target['guid'] then
			return {[LUAOBFUSACTOR_DECRYPT_STR_0("\168\186\236\197", "\24\195\211\130\161\166\99\16")]=kind,[LUAOBFUSACTOR_DECRYPT_STR_0("\82\2\251\43\86\2\97\22\224\40", "\118\38\99\137\76\51")]=target['guid'],[LUAOBFUSACTOR_DECRYPT_STR_0("\254\42\12\23\7\52\201\47\8\23\36\51", "\64\157\70\101\114\105")]=ts};
		end
		return nil;
	else
		return {[LUAOBFUSACTOR_DECRYPT_STR_0("\75\161\169\231", "\112\32\200\199\131")]=LUAOBFUSACTOR_DECRYPT_STR_0("\2\95\82\189", "\66\76\48\60\216\163\203"),[LUAOBFUSACTOR_DECRYPT_STR_0("\185\138\112\246\81\218\16\179\139\124\222\76", "\68\218\230\25\147\63\174")]=ts};
	end
end
local lastCastAttemptAt = {};
local function tryCastSkill(myChar, slot, target, spec)
	if (not Mods['Champions'] or not Mods['Champions']['TryPerformingSkill']) then
		return false;
	end
	local t = os.clock();
	if (lastCastAttemptAt[slot] and ((t - lastCastAttemptAt[slot]) < 0.14)) then
		return false;
	end
	local myPos = getPartPos(myChar);
	if not myPos then
		return false;
	end
	local aim = buildCastAim(myChar, myPos, spec, target);
	if not aim then
		return false;
	end
	lastCastAttemptAt[slot] = t;
	local ok, res = pcall(Mods['Champions'].TryPerformingSkill, Mods.Champions, LP, myChar, slot, aim);
	return ok and (res == true);
end
local activeProjectiles = {};
local activeGroundThreats = {};
local connections = {};
local function addThreatFromProjectile(projId, shotName, originCf, unitDir, speed, targetModel, casterModel, fromSkill)
	local myChar = getLocalChamp();
	if (not myChar or not casterModel or (casterModel == myChar)) then
		return;
	end
	if isAllyModel(casterModel, myChar) then
		return;
	end
	if ((fromSkill == LUAOBFUSACTOR_DECRYPT_STR_0("\157\56\90\65\183\191\51", "\214\205\74\51\44")) and (S['EvadeMode'] ~= LUAOBFUSACTOR_DECRYPT_STR_0("\219\64\238\188\67\242\94\231\253\99\233", "\23\154\44\130\156"))) then
		return;
	end
	local pd = Mods['ProjectileDefaultData'] and Mods['ProjectileDefaultData'][shotName];
	if (pd and (pd['Healing'] == true)) then
		return;
	end
	if (pd and (pd['Homing'] == true) and (S['EvadeMode'] ~= LUAOBFUSACTOR_DECRYPT_STR_0("\48\170\161\238\2\27\3\163\172\186\37", "\115\113\198\205\206\86"))) then
		return;
	end
	local range = ((pd and pd['Range']) or 60) * getGlobalRangeScale();
	local radius = (pd and pd['ExplosionRadius']) or 2.8;
	local spd = ((type(speed) == LUAOBFUSACTOR_DECRYPT_STR_0("\138\66\243\88\129\69", "\58\228\55\158")) and (speed > 1) and speed) or 90;
	activeProjectiles[tostring(projId)] = {[LUAOBFUSACTOR_DECRYPT_STR_0("\189\141", "\85\212\233\176\78\92\205")]=tostring(projId),[LUAOBFUSACTOR_DECRYPT_STR_0("\68\89\133\231", "\130\42\56\232")]=tostring(shotName or LUAOBFUSACTOR_DECRYPT_STR_0("\218\167\43\233\69\60\254\188\40\230", "\95\138\213\68\131\32")),[LUAOBFUSACTOR_DECRYPT_STR_0("\37\58\168\68\127\36", "\22\74\72\193\35")]=originCf['Position'],[LUAOBFUSACTOR_DECRYPT_STR_0("\40\112\246", "\56\76\25\132")]=Vector3.new(unitDir.X, 0, unitDir.Z)['Unit'],[LUAOBFUSACTOR_DECRYPT_STR_0("\77\209\174\35\203", "\175\62\161\203\70")]=spd,[LUAOBFUSACTOR_DECRYPT_STR_0("\46\220\205\20\48", "\85\92\189\163\115")]=range,[LUAOBFUSACTOR_DECRYPT_STR_0("\59\173\52\49\60\191", "\88\73\204\80")]=math.max(2.2, radius),[LUAOBFUSACTOR_DECRYPT_STR_0("\44\140\2\72\8\206", "\186\78\227\112\38\73")]=os.clock(),[LUAOBFUSACTOR_DECRYPT_STR_0("\241\86\229\116\84\127", "\26\156\55\157\53\51")]=math.min(6, (range / spd) + 0.5),[LUAOBFUSACTOR_DECRYPT_STR_0("\143\217\5\205\189\66", "\48\236\184\118\185\216")]=casterModel,[LUAOBFUSACTOR_DECRYPT_STR_0("\227\175\88\61\252\63\236\177\91", "\84\133\221\55\80\175")]=fromSkill,[LUAOBFUSACTOR_DECRYPT_STR_0("\180\244\7\133", "\60\221\135\68\198\167")]=false};
end
local function getRemoteInstance(name)
	if not Boba then
		Boba = ReplicatedStorage:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\204\178\250\130", "\185\142\221\152\227\34"));
	end
	local mod = Boba and Boba:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\117\202\83\239\79\54\228", "\151\56\165\55\154\35\83"));
	local deps = mod and mod:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\132\70\21\235\174\71\0\224\163\74\0\253", "\142\192\35\101"));
	local rem = deps and deps:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\228\112\36\172\243\137\191", "\118\182\21\73\195\135\236\204"));
	local insts = rem and rem:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\58\57\23\79\16\8\238\33\50\9\84\5\3\254\13\47", "\157\104\92\122\32\100\109"));
	return (insts and insts:FindFirstChild(name)) or nil;
end
local function hookThreatRemotes()
	local evProj = getRemoteInstance(LUAOBFUSACTOR_DECRYPT_STR_0("\147\180\192\192\56\36\153\162\175\163\233\195\47\34", "\203\195\198\175\170\93\71\237"));
	if (evProj and (evProj:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\28\78\51\218\69\20\217\56\78\48\193", "\156\78\43\94\181\49\113")) or evProj:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\71\230\214\166\7\74\120\112\228\193\145\14\78\118\102\237\225\181\14\77\109", "\25\18\136\164\195\107\35")))) then
		local c1 = evProj['OnClientEvent']:Connect(function(projId, serial, packedBuf, speed, _, _, _, _, _, targetModel, casterModel, fromSkill)
			if (not S['EvadeEnabled'] and not S['ShowThreats'] and not S['AutoFlashEvade']) then
				return;
			end
			if ((typeof(packedBuf) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\234\56\175\73\119\174", "\216\136\77\201\47\18\220\161")) or not Mods['BufferPack']) then
				return;
			end
			local okD, coords = pcall(Mods['BufferPack'].DecodeGroup, packedBuf, {[LUAOBFUSACTOR_DECRYPT_STR_0("\14\227\36\200\12\213\140\44\248\46\234\4\221\129\40\218\42\214\29\217", "\226\77\140\75\186\104\188")]=1});
			if (not okD or (type(coords) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\173\207\210\51\74", "\47\217\174\176\95"))) then
				return;
			end
			local originCf, dirVec = coords[1], coords[2];
			if ((typeof(originCf) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\155\251\100\3\191\81", "\70\216\189\22\98\210\52\24")) or (typeof(dirVec) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\236\218\160\147\220\200\140", "\179\186\191\195\231")) or (dirVec['Magnitude'] < 0.001)) then
				return;
			end
			local shotName = (Mods['ModelProvider'] and Mods['ModelProvider']:GetModelNameFromSerial(serial)) or LUAOBFUSACTOR_DECRYPT_STR_0("\202\55\23\240", "\132\153\95\120");
			addThreatFromProjectile(projId, shotName, originCf, dirVec.Unit, speed, targetModel, casterModel, fromSkill);
		end);
		table.insert(connections, c1);
	end
	local evDes = getRemoteInstance(LUAOBFUSACTOR_DECRYPT_STR_0("\129\160\1\39\242\217\180\184\190\11\9\242\201\180\163\189\23", "\192\209\210\110\77\151\186"));
	if (evDes and (evDes:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\210\6\47\230\235\193\197\21\39\231\235", "\164\128\99\66\137\159")) or evDes:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\53\135\251\187\12\128\232\188\12\140\219\187\13\134\253\187\37\159\236\176\20", "\222\96\233\137")))) then
		local c2 = evDes['OnClientEvent']:Connect(function(projId)
			activeProjectiles[tostring(projId)] = nil;
		end);
		table.insert(connections, c2);
	end
	local evSkill = getRemoteInstance(LUAOBFUSACTOR_DECRYPT_STR_0("\154\187\166\18\152\250\255\183\131\162\13\142\252\226\180\128\172\22\132\255", "\144\217\211\199\127\232\147"));
	if (evSkill and (evSkill:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\202\42\51\39\193\64\39\82\253\33\42", "\36\152\79\94\72\181\37\98")) or evSkill:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\226\214\85\58\219\209\70\61\219\221\117\58\218\215\83\58\242\206\66\49\195", "\95\183\184\39")))) then
		local c3 = evSkill['OnClientEvent']:Connect(function(plr, caster, skillId, aimPayload)
			if (not S['EvadeEnabled'] and not S['ShowThreats'] and not S['AutoFlashEvade']) then
				return;
			end
			if ((plr == LP) or (typeof(caster) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\156\49\244\50\85\142\1\176", "\98\213\95\135\70\52\224")) or not caster:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\211\172\205\114\88", "\52\158\195\169\23"))) then
				return;
			end
			local myChar = getLocalChamp();
			if (not myChar or (caster == myChar) or isAllyModel(caster, myChar)) then
				return;
			end
			if (type(aimPayload) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\110\189\48\120\131", "\235\26\220\82\20\230\85\27")) then
				return;
			end
			if ((skillId == LUAOBFUSACTOR_DECRYPT_STR_0("\184\179\224\207\117\154\184", "\20\232\193\137\162")) and (S['EvadeMode'] ~= LUAOBFUSACTOR_DECRYPT_STR_0("\3\211\201\230\211\132\5\116\35\203\214", "\17\66\191\165\198\135\236\119"))) then
				return;
			end
			local champName = tostring(caster:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\44\167\175\30\239\225\227\223", "\177\111\207\206\115\159\136\140")) or "");
			local spec = ((champName ~= "") and resolveSkillSpec(caster, champName, tostring(skillId))) or nil;
			local hasCC = spec and spec['book'] and (spec['book']['CC'] ~= nil);
			local kind = aimPayload['kind'];
			if (((kind == LUAOBFUSACTOR_DECRYPT_STR_0("\33\128\2\17\215\91\86\10\135\17\24", "\63\101\233\112\116\180\47")) or (kind == LUAOBFUSACTOR_DECRYPT_STR_0("\224\52\227\23", "\86\163\91\141\114\152")) or (kind == LUAOBFUSACTOR_DECRYPT_STR_0("\97\10\112\122\59\95", "\90\51\107\20\19"))) and (typeof(aimPayload.direction) == LUAOBFUSACTOR_DECRYPT_STR_0("\187\245\134\251\50\159\163", "\93\237\144\229\143"))) then
				local origin = getPartPos(caster);
				local d = aimPayload['direction'] * Vector3.new(1, 0, 1);
				if (origin and (d['Magnitude'] > 0.01)) then
					local len = (spec and spec['range']) or 42;
					local wid = (spec and spec['width']) or 6;
					local spd = (spec and spec['speed'] and (spec['speed'] > 5) and spec['speed']) or (len / 0.45);
					local key = LUAOBFUSACTOR_DECRYPT_STR_0("\22\247\227\13\52", "\38\117\150\144\121\107") .. tostring(caster:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\24\168\235\40\14\186\237\50\40\146\202", "\90\77\219\142")) or caster['Name']) .. "_" .. tostring(skillId) .. "_" .. tostring(math.floor(os.clock() * 10));
					activeProjectiles[key] = {[LUAOBFUSACTOR_DECRYPT_STR_0("\239\0", "\26\134\100\65\89\44\103")]=key,[LUAOBFUSACTOR_DECRYPT_STR_0("\255\226\61\38", "\196\145\131\80\67")]=(champName .. "." .. tostring(skillId)),[LUAOBFUSACTOR_DECRYPT_STR_0("\17\162\15\15\17\230", "\136\126\208\102\104\120")]=origin,[LUAOBFUSACTOR_DECRYPT_STR_0("\124\131\220", "\49\24\234\174\35\207\50\93")]=d['Unit'],[LUAOBFUSACTOR_DECRYPT_STR_0("\31\226\248\141\117", "\17\108\146\157\232")]=spd,[LUAOBFUSACTOR_DECRYPT_STR_0("\89\194\26\234\42", "\200\43\163\116\141\79")]=len,[LUAOBFUSACTOR_DECRYPT_STR_0("\173\55\57\138\165\231", "\131\223\86\93\227\208\148")]=math.max(2.5, wid * 0.55),[LUAOBFUSACTOR_DECRYPT_STR_0("\225\74\164\184\60\161", "\213\131\37\214\214\125")]=os.clock(),[LUAOBFUSACTOR_DECRYPT_STR_0("\43\42\61\158\230\35", "\129\70\75\69\223")]=math.min(1.6, (len / math.max(spd, 20)) + 0.45),[LUAOBFUSACTOR_DECRYPT_STR_0("\69\202\224\253\121\253", "\143\38\171\147\137\28")]=caster,[LUAOBFUSACTOR_DECRYPT_STR_0("\214\144\182\254\48\232\221\220\142", "\180\176\226\217\147\99\131")]=skillId,[LUAOBFUSACTOR_DECRYPT_STR_0("\218\170\12\36", "\103\179\217\79")]=hasCC};
				end
			elseif ((kind == LUAOBFUSACTOR_DECRYPT_STR_0("\102\184\31\212\85\133\172\68", "\195\42\215\124\181\33\236")) and (typeof(aimPayload.position) == LUAOBFUSACTOR_DECRYPT_STR_0("\59\92\52\42\42\234\94", "\152\109\57\87\94\69")) and (S['EvadeMode'] ~= LUAOBFUSACTOR_DECRYPT_STR_0("\202\220\3\175\178\193\92\167\237\196\74\140\176\222\77", "\200\153\183\106\195\222\178\52"))) then
				local rad = (spec and spec['width'] and (spec['width'] * 0.55)) or 10;
				table.insert(activeGroundThreats, {[LUAOBFUSACTOR_DECRYPT_STR_0("\49\230\134\41\76\72", "\58\82\131\232\93\41")]=aimPayload['position'],[LUAOBFUSACTOR_DECRYPT_STR_0("\145\86\212\28\72\44", "\95\227\55\176\117\61")]=math.max(4, rad),[LUAOBFUSACTOR_DECRYPT_STR_0("\29\102\51\66\185\29\109\2\95", "\203\120\30\67\43")]=(os.clock() + 1.25),[LUAOBFUSACTOR_DECRYPT_STR_0("\255\36\64\234", "\185\145\69\45\143")]=(champName .. "." .. tostring(skillId)),[LUAOBFUSACTOR_DECRYPT_STR_0("\131\12\58\133", "\188\234\127\121\198")]=hasCC});
			end
		end);
		table.insert(connections, c3);
	end
end
hookThreatRemotes();
local evadeActiveUntil = 0;
local currentEvadeTarget = nil;
local function pruneAndEvaluateThreats(myPosXZ, myRadius)
	local now = os.clock();
	local dangerList = {};
	for id, pr in pairs(activeProjectiles) do
		local age = now - pr['bornAt'];
		if ((age > pr['maxAge']) or not pr['caster'] or not pr['caster']['Parent']) then
			activeProjectiles[id] = nil;
		else
			local traveled = age * pr['speed'];
			if (traveled <= (pr['range'] + 4)) then
				local curOrigin = pr['origin'] + (pr['dir'] * math.max(0, traveled - 2));
				local remLen = math.max(4, (pr['range'] - traveled) + 4);
				local rel = myPosXZ - Vector3.new(curOrigin.X, 0, curOrigin.Z);
				local along = rel:Dot(pr.dir);
				if ((along >= -4) and (along <= remLen)) then
					local closest = Vector3.new(curOrigin.X, 0, curOrigin.Z) + (pr['dir'] * math.clamp(along, 0, remLen));
					local lateral = (myPosXZ - closest)['Magnitude'];
					local effRad = pr['radius'] + myRadius + S['EvadeMargin'];
					if (lateral <= effRad) then
						table.insert(dangerList, {[LUAOBFUSACTOR_DECRYPT_STR_0("\51\59\29\135", "\227\88\82\115")]=LUAOBFUSACTOR_DECRYPT_STR_0("\111\22\180\162", "\19\35\127\218\199\98"),p=pr,[LUAOBFUSACTOR_DECRYPT_STR_0("\31\247\5\241\25\232\30", "\130\124\155\106")]=closest,[LUAOBFUSACTOR_DECRYPT_STR_0("\217\202\226\170\177\247\112", "\223\181\171\150\207\195\150\28")]=lateral,[LUAOBFUSACTOR_DECRYPT_STR_0("\73\60\229\156\8\72", "\105\44\90\131\206")]=effRad,[LUAOBFUSACTOR_DECRYPT_STR_0("\235\244\187", "\94\159\128\210\217\104")]=math.max(0.01, along / math.max(pr.speed, 1)),[LUAOBFUSACTOR_DECRYPT_STR_0("\89\234\37\156", "\26\48\153\102\223\63\31\153")]=pr['isCC']});
					end
				end
			end
		end
	end
	for i = #activeGroundThreats, 1, -1 do
		local g = activeGroundThreats[i];
		if (now > g['expiresAt']) then
			table.remove(activeGroundThreats, i);
		else
			local centerXZ = Vector3.new(g['center'].X, 0, g['center'].Z);
			local dist = (myPosXZ - centerXZ)['Magnitude'];
			local effRad = g['radius'] + myRadius + (S['EvadeMargin'] * 0.6);
			if (dist <= effRad) then
				table.insert(dangerList, {[LUAOBFUSACTOR_DECRYPT_STR_0("\9\73\227\247", "\147\98\32\141")]=LUAOBFUSACTOR_DECRYPT_STR_0("\59\74\241\201\10\83", "\43\120\35\131\170\102\54"),g=g,[LUAOBFUSACTOR_DECRYPT_STR_0("\87\3\137\162\160\162\188\110", "\228\52\102\231\214\197\208")]=centerXZ,[LUAOBFUSACTOR_DECRYPT_STR_0("\26\233\102\222", "\182\126\128\21\170\138\235\121")]=dist,[LUAOBFUSACTOR_DECRYPT_STR_0("\142\220\51\212\135\23", "\102\235\186\85\134\230\115\80")]=effRad,[LUAOBFUSACTOR_DECRYPT_STR_0("\67\24\55", "\66\55\108\94\63\18\180")]=math.max(0.05, g['expiresAt'] - now),[LUAOBFUSACTOR_DECRYPT_STR_0("\29\158\166\20", "\57\116\237\229\87\71")]=g['isCC']});
			end
		end
	end
	return dangerList;
end
local function isPointSafe(ptXZ, myRadius)
	local now = os.clock();
	for _, pr in pairs(activeProjectiles) do
		local age = now - pr['bornAt'];
		local curOrigin = Vector3.new(pr['origin'].X, 0, pr['origin'].Z) + (pr['dir'] * math.max(0, (age * pr['speed']) - 2));
		local remLen = math.max(4, (pr['range'] - (age * pr['speed'])) + 4);
		local along = (ptXZ - curOrigin):Dot(pr.dir);
		if ((along >= -2) and (along <= remLen)) then
			local closest = curOrigin + (pr['dir'] * math.clamp(along, 0, remLen));
			if ((ptXZ - closest)['Magnitude'] <= (pr['radius'] + myRadius + 1.5)) then
				return false;
			end
		end
	end
	for _, g in ipairs(activeGroundThreats) do
		local cXZ = Vector3.new(g['center'].X, 0, g['center'].Z);
		if ((ptXZ - cXZ)['Magnitude'] <= (g['radius'] + myRadius + 1.2)) then
			return false;
		end
	end
	return true;
end
local function isWalkableDirection(myPos, dirXZ, dist)
	local rp = RaycastParams.new();
	rp['FilterType'] = Enum['RaycastFilterType']['Include'];
	local pf = Workspace:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\154\176\249\239\113\231\73\174\184\227\224\95\231\83\168\190\245\226\100", "\39\202\209\141\135\23\142"));
	local mp = Workspace:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\210\50\25", "\152\159\83\105\106\82"));
	local list = {};
	if pf then
		table.insert(list, pf);
	end
	if mp then
		table.insert(list, mp);
	end
	if (#list == 0) then
		return true;
	end
	rp['FilterDescendantsInstances'] = list;
	local res = Workspace:Raycast(myPos + Vector3.new(0, 2, 0), dirXZ * dist, rp);
	if (res and res['Instance'] and res['Instance']['CanCollide']) then
		return false;
	end
	return true;
end
local function stepEvade(myChar, myPos, myRadius, myHum)
	local myPosXZ = Vector3.new(myPos.X, 0, myPos.Z);
	local dangers = pruneAndEvaluateThreats(myPosXZ, myRadius);
	if (#dangers == 0) then
		if (os.clock() > evadeActiveUntil) then
			currentEvadeTarget = nil;
		end
		return false;
	end
	table.sort(dangers, function(a, b)
		return a['tti'] < b['tti'];
	end);
	local urgent = dangers[1];
	local candidates = {};
	if (urgent['kind'] == LUAOBFUSACTOR_DECRYPT_STR_0("\173\207\95\247", "\60\225\166\49\146\169")) then
		local d = urgent['p']['dir'];
		local perp1 = Vector3.new(-d['Z'], 0, d.X);
		local perp2 = Vector3.new(d.Z, 0, -d['X']);
		local stepNeed = math.max(8, (urgent['effRad'] - urgent['lateral']) + 4);
		table.insert(candidates, {[LUAOBFUSACTOR_DECRYPT_STR_0("\43\23\61", "\103\79\126\79\74\97")]=perp1,[LUAOBFUSACTOR_DECRYPT_STR_0("\190\118\192\103", "\122\218\31\179\19\62")]=stepNeed});
		table.insert(candidates, {[LUAOBFUSACTOR_DECRYPT_STR_0("\183\223\223", "\37\211\182\173\161\169\193")]=perp2,[LUAOBFUSACTOR_DECRYPT_STR_0("\243\51\94\205", "\217\151\90\45\185\72\27")]=stepNeed});
		table.insert(candidates, {[LUAOBFUSACTOR_DECRYPT_STR_0("\199\117\245", "\54\163\28\135\114")]=(perp1 + d)['Unit'],[LUAOBFUSACTOR_DECRYPT_STR_0("\44\210\78\150", "\31\72\187\61\226\46")]=(stepNeed + 2)});
		table.insert(candidates, {[LUAOBFUSACTOR_DECRYPT_STR_0("\199\15\81", "\68\163\102\35\178\39\30")]=(perp2 + d)['Unit'],[LUAOBFUSACTOR_DECRYPT_STR_0("\186\121\201\211", "\113\222\16\186\167\99\213\227")]=(stepNeed + 2)});
		table.insert(candidates, {[LUAOBFUSACTOR_DECRYPT_STR_0("\42\7\233", "\150\78\110\155")]=-d,[LUAOBFUSACTOR_DECRYPT_STR_0("\129\204\52\245", "\32\229\165\71\129\196\126\223")]=(stepNeed + 3)});
	else
		local away = myPosXZ - urgent['centerXZ'];
		local awayDir = ((away['Magnitude'] > 0.05) and away['Unit']) or Vector3.new(1, 0, 0);
		local stepNeed = math.max(8, (urgent['effRad'] - urgent['dist']) + 4);
		table.insert(candidates, {[LUAOBFUSACTOR_DECRYPT_STR_0("\199\128\214", "\181\163\233\164\225\225")]=awayDir,[LUAOBFUSACTOR_DECRYPT_STR_0("\84\130\45\99", "\23\48\235\94")]=stepNeed});
		table.insert(candidates, {[LUAOBFUSACTOR_DECRYPT_STR_0("\120\211\202", "\178\28\186\184\61\55\83")]=Vector3.new(-awayDir['Z'], 0, awayDir.X),[LUAOBFUSACTOR_DECRYPT_STR_0("\192\196\84\40", "\149\164\173\39\92\146\110")]=(stepNeed + 2)});
		table.insert(candidates, {[LUAOBFUSACTOR_DECRYPT_STR_0("\247\46\2", "\123\147\71\112\127\122")]=Vector3.new(awayDir.Z, 0, -awayDir['X']),[LUAOBFUSACTOR_DECRYPT_STR_0("\200\196\145\101", "\38\172\173\226\17")]=(stepNeed + 2)});
	end
	local chosenDest = nil;
	local chosenDir = nil;
	for _, cand in ipairs(candidates) do
		local ptXZ = myPosXZ + (cand['dir'] * cand['dist']);
		if (isPointSafe(ptXZ, myRadius) and isWalkableDirection(myPos, cand.dir, cand.dist)) then
			chosenDest = Vector3.new(ptXZ.X, myPos.Y, ptXZ.Z);
			chosenDir = cand['dir'];
			break;
		end
	end
	local hpPct = (myHum['Health'] / math.max(1, myHum.MaxHealth)) * 100;
	local shouldFlash = S['AutoFlashEvade'] and (not chosenDest or ((urgent['tti'] <= 0.22) and ((hpPct <= S['FlashLowHpPct']) or (S['FlashOnCC'] and urgent['isCC']))));
	if shouldFlash then
		local ready = isSkillReady(myChar, getLocalMatchCache(), LUAOBFUSACTOR_DECRYPT_STR_0("\107\29\45\252\69", "\143\45\113\76"));
		if ready then
			local fDir = chosenDir or candidates[1]['dir'];
			local aim = {[LUAOBFUSACTOR_DECRYPT_STR_0("\179\177\18\56", "\92\216\216\124")]=LUAOBFUSACTOR_DECRYPT_STR_0("\127\59\190\69\254\79\59\163\78\252\87", "\157\59\82\204\32"),[LUAOBFUSACTOR_DECRYPT_STR_0("\60\55\241\255\234\254\218\190\54", "\209\88\94\131\154\137\138\179")]=fDir,[LUAOBFUSACTOR_DECRYPT_STR_0("\46\173\197\111\22\12\35\43\47\168\202", "\66\72\193\164\28\126\67\81")]=myPos,[LUAOBFUSACTOR_DECRYPT_STR_0("\228\32\161\93\40\98\211\37\165\93\11\101", "\22\135\76\200\56\70")]=nowMs()};
			local okF, casted = pcall(Mods['Champions'].TryPerformingSkill, Mods.Champions, LP, myChar, LUAOBFUSACTOR_DECRYPT_STR_0("\171\60\249\55\85", "\129\237\80\152\68\61"), aim);
			if (okF and casted) then
				evadeActiveUntil = os.clock() + 0.15;
				return true;
			end
		end
	end
	if chosenDest then
		currentEvadeTarget = chosenDest;
		evadeActiveUntil = os.clock() + 0.22;
		if S['EvadeEnabled'] then
			if ((S['EvadeMethod'] == LUAOBFUSACTOR_DECRYPT_STR_0("\97\164\5\234\25\5\119\67\172\1\225\15", "\56\49\200\100\147\124\119")) and Mods['PlayerOrders'] and Mods['PlayerOrders']['MoveTo']) then
				pcall(Mods['PlayerOrders'].MoveTo, Mods.PlayerOrders, chosenDest);
			else
				pcall(function()
					myHum:MoveTo(chosenDest);
				end);
			end
		end
		return true;
	end
	return false;
end
local lastPrimaryAttackAt = 0;
local lastShopTick = 0;
local function runAutoCombo(myChar, myPos, myHum, evadingNow)
	local comboOn = isComboActive();
	local harassOn = S['AutoHarass'];
	if (not comboOn and not harassOn) then
		return;
	end
	local myMc = getLocalMatchCache();
	local champName = tostring(myChar:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\239\54\190\253\220\55\176\254", "\144\172\94\223")) or "");
	if (champName == "") then
		return;
	end
	if (S['AutoDetonateLuxE'] and (champName == LUAOBFUSACTOR_DECRYPT_STR_0("\8\26\186", "\39\68\111\194")) and Mods['Remotes']) then
		local eff = Workspace:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\243\160\225\194\122\163\197", "\215\182\198\135\167\25"));
		if eff then
			for _, ch in ipairs(eff:GetChildren()) do
				if tostring(ch.Name):find(LUAOBFUSACTOR_DECRYPT_STR_0("\161\92\242\100\152\74\239\70\153", "\40\237\41\138")) then
					local p = getPartPos(ch);
					if p then
						for _, e in ipairs(enemyCache) do
							if (Vector3.new(e['pos']['X'] - p['X'], 0, e['pos']['Z'] - p['Z'])['Magnitude'] <= 19) then
								pcall(Mods['Remotes'].FireEvent, Mods.Remotes, LUAOBFUSACTOR_DECRYPT_STR_0("\235\97\226\220\79\211\123\244\249\94\194\71\241\241\70\203\37", "\42\167\20\154\152"));
								break;
							end
						end
					end
				end
			end
		end
	end
	local slots = {};
	if (comboOn and S['AutoUlt']) then
		table.insert(slots, LUAOBFUSACTOR_DECRYPT_STR_0("\127\242\182\75\124\32\94\251", "\65\42\158\194\34\17"));
	end
	if S['AutoSkill2'] then
		table.insert(slots, LUAOBFUSACTOR_DECRYPT_STR_0("\41\44\91\0\33\191", "\142\122\71\50\108\77\141\123"));
	end
	if S['AutoSkill1'] then
		table.insert(slots, LUAOBFUSACTOR_DECRYPT_STR_0("\38\169\246\20\55\68", "\91\117\194\159\120"));
	end
	for _, slot in ipairs(slots) do
		local ready = isSkillReady(myChar, myMc, slot);
		if ready then
			local spec = resolveSkillSpec(myChar, champName, slot);
			local book = spec['book'];
			local useKind = (book and book['Use']) or LUAOBFUSACTOR_DECRYPT_STR_0("\41\22\55\20\57\226\44\21\9", "\68\122\125\94\120\85\145");
			if (useKind == LUAOBFUSACTOR_DECRYPT_STR_0("\54\16\195\71\224\220\187\27", "\218\119\124\175\62\168\185")) then
				if ((myHum['Health'] / math.max(1, myHum.MaxHealth)) < 0.78) then
					tryCastSkill(myChar, slot, {[LUAOBFUSACTOR_DECRYPT_STR_0("\181\255\91", "\164\197\144\40")]=myPos,[LUAOBFUSACTOR_DECRYPT_STR_0("\149\245\166", "\214\227\144\202\235\189")]=Vector3.new(0, 0, 0),[LUAOBFUSACTOR_DECRYPT_STR_0("\234\176\142\127", "\92\141\197\231\27\112\211\51")]=getTargetGuid(myChar)}, spec);
				end
			elseif ((useKind == LUAOBFUSACTOR_DECRYPT_STR_0("\213\250\134\165\249\231\236\158\166", "\177\134\159\234\195")) or (useKind == LUAOBFUSACTOR_DECRYPT_STR_0("\156\231\51\185\225\188\248\43\165", "\169\221\139\95\192")) or (useKind == LUAOBFUSACTOR_DECRYPT_STR_0("\237\142\115\57\0\51\216\141", "\70\190\235\31\95\66"))) then
				local nearest = pickBestTarget(myPos, 55, S.TargetPriority, false);
				if nearest then
					tryCastSkill(myChar, slot, nearest, spec);
				end
			else
				local searchRange = math.min(spec['range'] + 4, 140);
				if (useKind == LUAOBFUSACTOR_DECRYPT_STR_0("\152\227\25\237\207\175\239\10", "\133\218\130\122\134")) then
					searchRange = math.min(searchRange, 32);
				end
				local target = pickBestTarget(myPos, searchRange, S.TargetPriority, harassOn and S['FarmUnits'] and (slot ~= LUAOBFUSACTOR_DECRYPT_STR_0("\9\243\247\205\209\162\44\57", "\88\92\159\131\164\188\195")));
				if (target and not ((slot == LUAOBFUSACTOR_DECRYPT_STR_0("\181\34\171\66\218\234\201\133", "\189\224\78\223\43\183\139")) and target['isUnit'])) then
					local okGate = true;
					if (slot == LUAOBFUSACTOR_DECRYPT_STR_0("\27\240\158\31\204\47\232\143", "\161\78\156\234\118")) then
						if ((useKind == LUAOBFUSACTOR_DECRYPT_STR_0("\130\175\204\223\178\163\204", "\188\199\215\169")) or (book and book['ExecuteHealth']) or S['UltExecuteOnly']) then
							local thresh = (book and book['ExecuteHealth']) or (S['UltExecutePct'] / 100);
							if S['UltExecuteOnly'] then
								thresh = math.max(thresh, S['UltExecutePct'] / 100);
							end
							if (target['hpPct'] > thresh) then
								okGate = false;
							end
						end
						if (S['AutoYasuoUlt'] and (champName == LUAOBFUSACTOR_DECRYPT_STR_0("\197\8\76\110\231", "\136\156\105\63\27"))) then
							local knocked = target['model']:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\57\153\127\50\36\167\119\59\24\135\108\36", "\84\123\236\25")) or target['model']:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\210\158\172\17\147\134\229\152\186\18\162\177\245\143", "\213\144\235\202\119\204"));
							if (not knocked and Mods['Buffs'] and Mods['Buffs']['HasBuff']) then
								local okK, hk = pcall(Mods['Buffs'].HasBuff, Mods.Buffs, target.model, LUAOBFUSACTOR_DECRYPT_STR_0("\8\22\209\41\35\54\93", "\45\67\120\190\74\72\67"));
								local okS, hs = pcall(Mods['Buffs'].HasBuff, Mods.Buffs, target.model, LUAOBFUSACTOR_DECRYPT_STR_0("\19\55\254\181\252\134\234\236\36", "\137\64\66\141\197\153\232\142"));
								knocked = (okK and hk) or (okS and hs);
							end
							if not knocked then
								okGate = false;
							end
						end
					end
					if okGate then
						tryCastSkill(myChar, slot, target, spec);
					end
				end
			end
		end
	end
	if (comboOn and S['FlashEngage'] and isSkillReady(myChar, myMc, LUAOBFUSACTOR_DECRYPT_STR_0("\37\220\35\181\128", "\232\99\176\66\198"))) then
		local finisher = pickBestTarget(myPos, 52, LUAOBFUSACTOR_DECRYPT_STR_0("\192\46\63\3\104\153\185\4\220\97\109", "\76\140\65\72\102\27\237\153"), false);
		if (finisher and ((finisher['hpPct'] * 100) <= S['FlashEngageHpPct']) and (finisher['dist'] > 18)) then
			local fSpec = resolveSkillSpec(myChar, champName, LUAOBFUSACTOR_DECRYPT_STR_0("\108\214\23\193\223", "\222\42\186\118\178\183\97"));
			tryCastSkill(myChar, LUAOBFUSACTOR_DECRYPT_STR_0("\123\224\69\153\85", "\234\61\140\36"), finisher, fSpec);
		end
	end
	if (comboOn and S['AutoPrimary'] and not evadingNow) then
		local pSpec = resolveSkillSpec(myChar, champName, LUAOBFUSACTOR_DECRYPT_STR_0("\17\207\179\127\14\51\196", "\111\65\189\218\18"));
		local atkRange = math.max(10, pSpec['range'] + 2);
		local target = pickBestTarget(myPos, atkRange, S.TargetPriority, S.FarmUnits);
		if target then
			local now = os.clock();
			if ((now - lastPrimaryAttackAt) >= 0.18) then
				lastPrimaryAttackAt = now;
				if (S['Orbwalk'] and Mods['PlayerOrders'] and Mods['PlayerOrders']['AttackTarget']) then
					pcall(Mods['PlayerOrders'].AttackTarget, Mods.PlayerOrders, target.model);
				else
					tryCastSkill(myChar, LUAOBFUSACTOR_DECRYPT_STR_0("\115\89\18\56\10\78\182", "\207\35\43\123\85\107\60"), target, pSpec);
				end
			end
		end
	end
end
local function scoreAugmentCard(cardName, prefStats)
	local sc = 50;
	local augTable = Mods['AugmentData'] and Mods['AugmentData']['Augments'];
	local row = augTable and augTable[cardName];
	if row then
		if (row['Tier'] == LUAOBFUSACTOR_DECRYPT_STR_0("\64\184\169\249\116\113\190\169\233", "\25\16\202\192\138")) then
			sc = sc + 300;
		elseif (row['Tier'] == LUAOBFUSACTOR_DECRYPT_STR_0("\218\196\161\230", "\148\157\171\205\130\201")) then
			sc = sc + 200;
		elseif (row['Tier'] == LUAOBFUSACTOR_DECRYPT_STR_0("\16\221\120\63\212\228", "\150\67\180\20\73\177")) then
			sc = sc + 100;
		end
		if ((type(row.BenefitingStats) == LUAOBFUSACTOR_DECRYPT_STR_0("\153\25\24\65\136", "\45\237\120\122")) and (type(prefStats) == LUAOBFUSACTOR_DECRYPT_STR_0("\195\233\160\32\210", "\76\183\136\194"))) then
			for _, st in ipairs(row.BenefitingStats) do
				if prefStats[st] then
					sc = sc + 40;
				end
			end
		end
	end
	return sc;
end
local function stepShopAndProgression(myChar, myPos)
	local now = os.clock();
	if ((now - lastShopTick) < 0.45) then
		return;
	end
	lastShopTick = now;
	local myMc = getLocalMatchCache();
	if (not myMc or not Mods['Remotes']) then
		return;
	end
	if (S['AutoUpgradeSkills'] and Mods['StatHandler'] and Mods['StatHandler']['GetSkillUpgradePointsAvailable']) then
		local okP, pts = pcall(Mods['StatHandler'].GetSkillUpgradePointsAvailable, Mods.StatHandler, myChar);
		if (okP and (type(pts) == LUAOBFUSACTOR_DECRYPT_STR_0("\116\243\232\58\85\93", "\116\26\134\133\88\48\47")) and (pts > 0)) then
			local order = ((S['UpgradeOrder'] == LUAOBFUSACTOR_DECRYPT_STR_0("\43\205\180\164\227\50\45\147\224\186\253\65\79", "\18\126\161\192\132\221")) and {LUAOBFUSACTOR_DECRYPT_STR_0("\106\36\186\13\91\94\60\171", "\54\63\72\206\100"),LUAOBFUSACTOR_DECRYPT_STR_0("\251\82\76\118\233\41", "\27\168\57\37\26\133"),LUAOBFUSACTOR_DECRYPT_STR_0("\30\161\117\164\219\124", "\183\77\202\28\200")}) or {LUAOBFUSACTOR_DECRYPT_STR_0("\34\63\157\1\26\50\157\13", "\104\119\83\233"),LUAOBFUSACTOR_DECRYPT_STR_0("\198\243\46\46\79\164", "\35\149\152\71\66"),LUAOBFUSACTOR_DECRYPT_STR_0("\42\227\75\188\54\75", "\90\121\136\34\208")};
			for _, slot in ipairs(order) do
				pcall(Mods['Remotes'].FireEvent, Mods.Remotes, LUAOBFUSACTOR_DECRYPT_STR_0("\244\26\84\10\242\30\82\12\198\10\80\45\204\7\89\18", "\126\167\110\53"), slot);
			end
		end
	end
	if (S['AutoPickAugment'] or S['AutoBuyShopAugment']) then
		local offersFolder = myMc:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\28\5\41\245\217\49\41\63\40\254\217\45\46", "\95\93\112\78\152\188"));
		local champName = tostring(myChar:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\226\253\132\24\244\183\221\207", "\178\161\149\229\117\132\222")) or "");
		local prefStats = (Mods['ChampionData'] and Mods['ChampionData'][champName] and Mods['ChampionData'][champName]['PreferredStats']) or nil;
		if offersFolder then
			local gold = tonumber(myMc:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\175\212\209\168", "\67\232\187\189\204\193\118\198"))) or 0;
			for _, offer in ipairs(offersFolder:GetChildren()) do
				if (offer:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\173\33\185\36\62\16", "\143\235\78\213\64\91\98")) and (type(offer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\162\78\130\236\98\159\137", "\214\237\40\228\137\16"))) == LUAOBFUSACTOR_DECRYPT_STR_0("\150\247\253\208\13\161", "\198\229\131\143\185\99"))) then
					local pickCost = tonumber(offer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\97\133\171\120\114\131\187\103", "\19\49\236\200"))) or 0;
					local cards = offer:GetChildren();
					if (#cards > 0) then
						local bestCard, bestScore = nil, -1;
						for _, card in ipairs(cards) do
							local aid = tostring(card:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\223\34\241\186\225\180\234\30\242", "\218\158\87\150\215\132")) or card['Name']);
							local sc = scoreAugmentCard(aid, prefStats);
							if (sc > bestScore) then
								bestScore = sc;
								bestCard = card;
							end
						end
						local rerolls = tonumber(offer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\201\27\203\237\58\46\222", "\173\155\126\185\130\86\66"))) or 0;
						local rerollCost = tonumber(offer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\215\163\168\200\132\224\198\169\169\211", "\140\133\198\218\167\232"))) or 0;
						if (S['AutoRerollSilver'] and (rerolls > 0) and (bestScore < 160) and (gold >= rerollCost)) then
							pcall(Mods['Remotes'].FireEvent, Mods.Remotes, LUAOBFUSACTOR_DECRYPT_STR_0("\152\47\160\126\140\135\43\166\114\136\185\15\161\122\137\176\32\160\110", "\228\213\78\212\29"), offer);
							return;
						end
						if ((pickCost <= 0) and S['AutoPickAugment'] and bestCard) then
							pcall(Mods['Remotes'].FireEvent, Mods.Remotes, LUAOBFUSACTOR_DECRYPT_STR_0("\170\77\162\6\227\180\73\186\0\232\147\109\163\2\230\130\66\162", "\139\231\44\214\101"), offer, bestCard);
							return;
						elseif ((pickCost > 0) and S['AutoBuyShopAugment'] and (gold >= pickCost) and bestCard) then
							pcall(Mods['Remotes'].FireEvent, Mods.Remotes, LUAOBFUSACTOR_DECRYPT_STR_0("\244\238\18\93\24\130\52\26\220\236\18\109\24\190\33\55\204\232\11\91\30\165\16\24\221\204\9\80\4\184\63\3\220", "\118\185\143\102\62\112\209\81"), offer, bestCard);
							return;
						end
					end
				end
			end
		elseif (S['AutoBuyShopAugment'] and S['AutoOpenDeadShop']) then
			local hum = getHum(myChar);
			local gold = tonumber(myMc:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\123\127\37\226", "\88\60\16\73\134\197\117\124"))) or 0;
			local shopCost = (Mods['AugmentData'] and Mods['AugmentData']['Shop'] and Mods['AugmentData']['Shop']['ActivationCost']) or 500;
			if (hum and (hum['Health'] <= 0) and (gold >= shopCost)) then
				pcall(Mods['Remotes'].FireEvent, Mods.Remotes, LUAOBFUSACTOR_DECRYPT_STR_0("\125\235\236\203\73\127\250\253\198\96\69\237\245\205\79\68\217\240\199\81\103\226\241\196\68\116\239\249\204", "\33\48\138\152\168"));
			end
		end
	end
	if S['AutoClaimDrops'] then
		local drops = Workspace:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\81\26\57\84\207\35\86\4\63\65\210", "\87\18\118\80\49\161"));
		if drops then
			for _, d in ipairs(drops:GetChildren()) do
				local dp = getPartPos(d);
				if (dp and (Vector3.new(dp['X'] - myPos['X'], 0, dp['Z'] - myPos['Z'])['Magnitude'] <= 14)) then
					pcall(Mods['Remotes'].FireEvent, Mods.Remotes, LUAOBFUSACTOR_DECRYPT_STR_0("\97\31\206\163\184\104\12\213\176\163\111\18\219\169\189", "\208\44\126\186\192"), d.Name);
				end
			end
		end
	end
end
local drawingSupported = ((type(Drawing) == LUAOBFUSACTOR_DECRYPT_STR_0("\227\27\166\202\17", "\46\151\122\196\166\116\156\169")) or (type(Drawing) == LUAOBFUSACTOR_DECRYPT_STR_0("\240\254\67\8\255\228\249\71", "\155\133\141\38\122"))) and (type(Drawing.new) == LUAOBFUSACTOR_DECRYPT_STR_0("\35\63\162\66\91\118\170\43", "\197\69\74\204\33\47\31"));
local espPool = {};
local threatLinePool = {};
local threatCirclePool = {};
local selfRingLines = {};
local evadePathLine = nil;
local chamsMap = {};
local function newDraw(kind, props)
	if not drawingSupported then
		return nil;
	end
	local ok, obj = pcall(Drawing.new, kind);
	if (not ok or not obj) then
		return nil;
	end
	for k, v in pairs(props) do
		pcall(function()
			obj[k] = v;
		end);
	end
	return obj;
end
local function clearVisualPools()
	for _, slot in pairs(espPool) do
		pcall(function()
			if slot['box'] then
				slot['box']:Remove();
			end
		end);
		pcall(function()
			if slot['hpBg'] then
				slot['hpBg']:Remove();
			end
		end);
		pcall(function()
			if slot['hpFill'] then
				slot['hpFill']:Remove();
			end
		end);
		pcall(function()
			if slot['label'] then
				slot['label']:Remove();
			end
		end);
		pcall(function()
			if slot['cds'] then
				slot['cds']:Remove();
			end
		end);
	end
	table.clear(espPool);
	for _, l in ipairs(threatLinePool) do
		pcall(function()
			l:Remove();
		end);
	end
	table.clear(threatLinePool);
	for _, c in ipairs(threatCirclePool) do
		pcall(function()
			c:Remove();
		end);
	end
	table.clear(threatCirclePool);
	for _, l in ipairs(selfRingLines) do
		pcall(function()
			l:Remove();
		end);
	end
	table.clear(selfRingLines);
	if evadePathLine then
		pcall(function()
			evadePathLine:Remove();
		end);
		evadePathLine = nil;
	end
	for m, hl in pairs(chamsMap) do
		pcall(function()
			if (hl and hl['Parent']) then
				hl:Destroy();
			end
		end);
		chamsMap[m] = nil;
	end
end
local function fmtCd(mc, slot)
	if not mc then
		return "?";
	end
	local val = mc:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\211\107\101", "\231\144\47\58") .. slot);
	if (type(val) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\188\205\215\119\29\47", "\89\210\184\186\21\120\93\175")) then
		return LUAOBFUSACTOR_DECRYPT_STR_0("\158\120", "\90\209\51\28\181\25");
	end
	local rem = val - Workspace:GetServerTimeNow();
	if (rem <= 0.05) then
		return LUAOBFUSACTOR_DECRYPT_STR_0("\255\80", "\223\176\27\55\142");
	end
	return tostring(math.ceil(rem)) .. "s";
end
local function renderVisuals(myChar, myPos)
	local cam = Workspace['CurrentCamera'];
	if not cam then
		return;
	end
	local chamsActiveCount = 0;
	for model, hl in pairs(chamsMap) do
		if (not S['EspChams'] or not model['Parent'] or not getHum(model) or (getHum(model)['Health'] <= 0)) then
			pcall(function()
				if hl then
					hl:Destroy();
				end
			end);
			chamsMap[model] = nil;
		end
	end
	if S['EspChams'] then
		for _, e in ipairs(enemyCache) do
			if (chamsActiveCount >= CONFIG['MAX_CHAMS']) then
				break;
			end
			chamsActiveCount = chamsActiveCount + 1;
			local hl = chamsMap[e['model']];
			if (not hl or not hl['Parent']) then
				hl = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\12\178\201\189\40\178\201\189\48", "\213\68\219\174"));
				hl['Name'] = LUAOBFUSACTOR_DECRYPT_STR_0("\52\195\42\226\39\203\38\92\3\225\46\247\9\205\62\114", "\31\107\128\67\135\74\165\95");
				hl['FillColor'] = Color3.fromRGB(255, 70, 90);
				hl['OutlineColor'] = Color3.fromRGB(255, 220, 220);
				hl['FillTransparency'] = 0.55;
				hl['OutlineTransparency'] = 0.1;
				hl['DepthMode'] = Enum['HighlightDepthMode']['AlwaysOnTop'];
				hl['Adornee'] = e['model'];
				hl['Parent'] = e['model'];
				chamsMap[e['model']] = hl;
			end
		end
	end
	if not drawingSupported then
		return;
	end
	local usedEsp = {};
	if S['EspEnabled'] then
		for idx, e in ipairs(enemyCache) do
			local headPos = e['pos'] + Vector3.new(0, 6.5, 0);
			local footPos = e['pos'] - Vector3.new(0, 5.5, 0);
			local hs, on1 = cam:WorldToViewportPoint(headPos);
			local fs, on2 = cam:WorldToViewportPoint(footPos);
			if ((on1 or on2) and (hs['Z'] > 0) and (fs['Z'] > 0)) then
				local boxH = math.clamp(math.abs(fs['Y'] - hs['Y']), 16, 260);
				local boxW = boxH * 0.65;
				local bx = hs['X'] - (boxW * 0.5);
				local by = math.min(hs.Y, fs.Y);
				local slot = espPool[idx];
				if not slot then
					slot = {[LUAOBFUSACTOR_DECRYPT_STR_0("\218\231\228", "\209\184\136\156\45\33")]=newDraw(LUAOBFUSACTOR_DECRYPT_STR_0("\52\217\96\9\170\2", "\216\103\168\21\104"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\76\165\74\167\115\163\70\183\107", "\196\24\205\35")]=1.5,[LUAOBFUSACTOR_DECRYPT_STR_0("\8\130\239\10\43\143", "\102\78\235\131")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\217\33\56\75\85", "\84\154\78\84\36\39\89\215")]=Color3.fromRGB(255, 85, 95)}),[LUAOBFUSACTOR_DECRYPT_STR_0("\245\241\116\95", "\101\157\129\54\56")]=newDraw(LUAOBFUSACTOR_DECRYPT_STR_0("\46\184\159\170\49\124", "\25\125\201\234\203\67"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\95\253\20\15\17\35", "\115\25\148\120\99\116\71")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\47\50\181\43\83", "\33\108\93\217\68")]=Color3.fromRGB(15, 15, 18)}),[LUAOBFUSACTOR_DECRYPT_STR_0("\211\91\135\164\215\71", "\205\187\43\193")]=newDraw(LUAOBFUSACTOR_DECRYPT_STR_0("\205\99\16\222\236\119", "\191\158\18\101"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\227\202\139\187\170\193", "\207\165\163\231\215")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\229\246\245\89\54", "\16\166\153\153\54\68")]=Color3.fromRGB(75, 230, 120)}),[LUAOBFUSACTOR_DECRYPT_STR_0("\222\178\194\67\56", "\153\178\211\160\38\84\65")]=newDraw(LUAOBFUSACTOR_DECRYPT_STR_0("\182\14\66\63", "\75\226\107\58"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\107\215\11\127", "\173\56\190\113\26\113\162")]=13,[LUAOBFUSACTOR_DECRYPT_STR_0("\232\219\35\17\242\217", "\151\171\190\77\101")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\234\58\236\165\241\115\14", "\107\165\79\152\201\152\29")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\116\65\228\196\70", "\31\55\46\136\171\52")]=Color3.fromRGB(245, 245, 250)}),[LUAOBFUSACTOR_DECRYPT_STR_0("\210\44\207", "\148\177\72\188")]=newDraw(LUAOBFUSACTOR_DECRYPT_STR_0("\146\179\79\199", "\179\198\214\55"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\195\5\104\115", "\179\144\108\18\22\37")]=12,[LUAOBFUSACTOR_DECRYPT_STR_0("\229\166\21\157\202\212", "\175\166\195\123\233")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\192\215\73\69\249\225\199", "\144\143\162\61\41")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\195\220\17\95\96", "\83\128\179\125\48\18\231")]=Color3.fromRGB(255, 210, 95)})};
					espPool[idx] = slot;
				end
				usedEsp[idx] = true;
				if slot['box'] then
					slot['box']['Visible'] = S['EspBoxes'];
					slot['box']['Position'] = Vector2.new(bx, by);
					slot['box']['Size'] = Vector2.new(boxW, boxH);
				end
				if (slot['hpBg'] and slot['hpFill']) then
					slot['hpBg']['Visible'] = S['EspHealth'];
					slot['hpFill']['Visible'] = S['EspHealth'];
					if S['EspHealth'] then
						slot['hpBg']['Position'] = Vector2.new(bx - 5, by);
						slot['hpBg']['Size'] = Vector2.new(3, boxH);
						local fh = boxH * math.clamp(e.hpPct, 0, 1);
						slot['hpFill']['Position'] = Vector2.new(bx - 5, by + (boxH - fh));
						slot['hpFill']['Size'] = Vector2.new(3, fh);
						slot['hpFill']['Color'] = Color3.fromRGB(math.floor(255 * (1 - e['hpPct'])), math.floor(235 * e['hpPct']), 70);
					end
				end
				if slot['label'] then
					slot['label']['Visible'] = true;
					slot['label']['Text'] = e['champ'] .. LUAOBFUSACTOR_DECRYPT_STR_0("\29\140", "\126\61\215\147\189\39") .. tostring(math.floor(e.hp)) .. "]";
					slot['label']['Position'] = Vector2.new(hs.X, by - 15);
				end
				if slot['cds'] then
					slot['cds']['Visible'] = S['EspCooldowns'];
					if S['EspCooldowns'] then
						slot['cds']['Text'] = LUAOBFUSACTOR_DECRYPT_STR_0("\75\174\71", "\37\24\159\125") .. fmtCd(e.mc, LUAOBFUSACTOR_DECRYPT_STR_0("\233\173\124\78\214\247", "\34\186\198\21")) .. LUAOBFUSACTOR_DECRYPT_STR_0("\184\59\151\7", "\162\152\104\165\61") .. fmtCd(e.mc, LUAOBFUSACTOR_DECRYPT_STR_0("\254\36\187\113\124\183", "\133\173\79\210\29\16")) .. LUAOBFUSACTOR_DECRYPT_STR_0("\205\78\183", "\75\237\28\141") .. fmtCd(e.mc, LUAOBFUSACTOR_DECRYPT_STR_0("\233\83\216\184\34\26\243\228", "\129\188\63\172\209\79\123\135")) .. LUAOBFUSACTOR_DECRYPT_STR_0("\0\194\188", "\173\32\132\134") .. fmtCd(e.mc, LUAOBFUSACTOR_DECRYPT_STR_0("\104\23\9\252\166", "\173\46\123\104\143\206\81"));
						slot['cds']['Position'] = Vector2.new(hs.X, by + boxH + 2);
					end
				end
			end
		end
	end
	for idx, slot in pairs(espPool) do
		if not usedEsp[idx] then
			if slot['box'] then
				slot['box']['Visible'] = false;
			end
			if slot['hpBg'] then
				slot['hpBg']['Visible'] = false;
			end
			if slot['hpFill'] then
				slot['hpFill']['Visible'] = false;
			end
			if slot['label'] then
				slot['label']['Visible'] = false;
			end
			if slot['cds'] then
				slot['cds']['Visible'] = false;
			end
		end
	end
	local lineIdx, circIdx = 0, 0;
	if S['ShowThreats'] then
		local now = os.clock();
		for _, pr in pairs(activeProjectiles) do
			if (lineIdx < CONFIG['MAX_THREAT_LINES']) then
				local age = now - pr['bornAt'];
				local pStart = pr['origin'] + (pr['dir'] * age * pr['speed']);
				local pEnd = pr['origin'] + (pr['dir'] * pr['range']);
				local s1, v1 = cam:WorldToViewportPoint(pStart);
				local s2, v2 = cam:WorldToViewportPoint(pEnd);
				if ((v1 or v2) and (s1['Z'] > 0) and (s2['Z'] > 0)) then
					lineIdx = lineIdx + 1;
					local dl = threatLinePool[lineIdx];
					if not dl then
						dl = newDraw(LUAOBFUSACTOR_DECRYPT_STR_0("\152\20\44\143", "\97\212\125\66\234\37\227"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\190\235\191\54\21\132\230\165\38", "\126\234\131\214\85")]=2.2,[LUAOBFUSACTOR_DECRYPT_STR_0("\167\218\69\85\93", "\47\228\181\41\58")]=Color3.fromRGB(255, 90, 90)});
						threatLinePool[lineIdx] = dl;
					end
					if dl then
						dl['Visible'] = true;
						dl['From'] = Vector2.new(s1.X, s1.Y);
						dl['To'] = Vector2.new(s2.X, s2.Y);
					end
				end
			end
		end
		for _, g in ipairs(activeGroundThreats) do
			if (circIdx < CONFIG['MAX_THREAT_CIRCLES']) then
				local cs, on = cam:WorldToViewportPoint(g.center);
				if (on and (cs['Z'] > 0)) then
					circIdx = circIdx + 1;
					local dc = threatCirclePool[circIdx];
					if not dc then
						dc = newDraw(LUAOBFUSACTOR_DECRYPT_STR_0("\133\245\203\56\15\53", "\127\198\156\185\91\99\80"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\193\18\197\243\172\5\60\205\230", "\190\149\122\172\144\199\107\89")]=2,[LUAOBFUSACTOR_DECRYPT_STR_0("\28\16\252\205\247\54\0\226", "\158\82\101\145\158")]=24,[LUAOBFUSACTOR_DECRYPT_STR_0("\86\247\14\26\65\116", "\36\16\158\98\118")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\227\25\207\244\74", "\133\160\118\163\155\56\136\71")]=Color3.fromRGB(255, 130, 60)});
						threatCirclePool[circIdx] = dc;
					end
					if dc then
						local edgeS = cam:WorldToViewportPoint(g['center'] + (cam['CFrame']['RightVector'] * g['radius']));
						dc['Visible'] = true;
						dc['Position'] = Vector2.new(cs.X, cs.Y);
						dc['Radius'] = math.clamp(math.abs(edgeS['X'] - cs['X']), 12, 240);
					end
				end
			end
		end
	end
	for i = lineIdx + 1, #threatLinePool do
		threatLinePool[i]['Visible'] = false;
	end
	for i = circIdx + 1, #threatCirclePool do
		threatCirclePool[i]['Visible'] = false;
	end
	if (S['ShowEvadeLine'] and currentEvadeTarget and (os.clock() <= evadeActiveUntil)) then
		local a, vA = cam:WorldToViewportPoint(myPos);
		local b, vB = cam:WorldToViewportPoint(currentEvadeTarget);
		if ((vA or vB) and (a['Z'] > 0) and (b['Z'] > 0)) then
			if not evadePathLine then
				evadePathLine = newDraw(LUAOBFUSACTOR_DECRYPT_STR_0("\218\171\127\247", "\213\150\194\17\146\214\127"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\47\161\173\215\77\170\167\37\8", "\86\123\201\196\180\38\196\194")]=2.5,[LUAOBFUSACTOR_DECRYPT_STR_0("\212\231\213\160\229", "\207\151\136\185")]=Color3.fromRGB(80, 255, 160)});
			end
			if evadePathLine then
				evadePathLine['Visible'] = true;
				evadePathLine['From'] = Vector2.new(a.X, a.Y);
				evadePathLine['To'] = Vector2.new(b.X, b.Y);
			end
		elseif evadePathLine then
			evadePathLine['Visible'] = false;
		end
	elseif evadePathLine then
		evadePathLine['Visible'] = false;
	end
	if (S['ShowSelfRange'] and myChar and myPos) then
		local champName = tostring(myChar:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\139\139\41\143\100\113\126\166", "\17\200\227\72\226\20\24")) or "");
		local spec = resolveSkillSpec(myChar, champName, S.SelfRangeSlot);
		local r = (spec and spec['range']) or 30;
		local segs = CONFIG['SELF_RING_SEGMENTS'];
		local step = (math['pi'] * 2) / segs;
		for i = 1, segs do
			local a1, a2 = (i - 1) * step, i * step;
			local w1 = Vector3.new(myPos['X'] + (math.cos(a1) * r), myPos['Y'] - 2, myPos['Z'] + (math.sin(a1) * r));
			local w2 = Vector3.new(myPos['X'] + (math.cos(a2) * r), myPos['Y'] - 2, myPos['Z'] + (math.sin(a2) * r));
			local p1, o1 = cam:WorldToViewportPoint(w1);
			local p2, o2 = cam:WorldToViewportPoint(w2);
			local ln = selfRingLines[i];
			if not ln then
				ln = newDraw(LUAOBFUSACTOR_DECRYPT_STR_0("\156\72\21\210", "\159\208\33\123\183\169\145\143"), {[LUAOBFUSACTOR_DECRYPT_STR_0("\198\82\49\53\249\84\61\37\225", "\86\146\58\88")]=1.4,[LUAOBFUSACTOR_DECRYPT_STR_0("\123\208\230\207\188", "\154\56\191\138\160\206\137\86")]=Color3.fromRGB(110, 200, 255),[LUAOBFUSACTOR_DECRYPT_STR_0("\178\75\244\137\111\42\128\222\131\87\246\158", "\172\230\57\149\231\28\90\225")]=0.65});
				selfRingLines[i] = ln;
			end
			if ln then
				if ((o1 or o2) and (p1['Z'] > 0) and (p2['Z'] > 0)) then
					ln['Visible'] = true;
					ln['From'] = Vector2.new(p1.X, p1.Y);
					ln['To'] = Vector2.new(p2.X, p2.Y);
				else
					ln['Visible'] = false;
				end
			end
		end
	else
		for i = 1, #selfRingLines do
			selfRingLines[i]['Visible'] = false;
		end
	end
end
local lastSpeedChar = nil;
local lastSpeedVal = 1;
local lastPlayAgainAt = 0;
local function applyMoveAndCam(myChar)
	if (S['WalkspeedBoost'] and myChar) then
		if (Mods['WalkspeedManager'] and Mods['WalkspeedManager']['AddWalkspeedMultiplier']) then
			if ((lastSpeedChar ~= myChar) or (math.abs(lastSpeedVal - S['WalkspeedMult']) > 0.005)) then
				pcall(Mods['WalkspeedManager'].AddWalkspeedMultiplier, Mods.WalkspeedManager, myChar, LUAOBFUSACTOR_DECRYPT_STR_0("\33\163\131\223\38\194\47\165\144\215", "\187\98\202\230\178\72"), S.WalkspeedMult);
				lastSpeedChar = myChar;
				lastSpeedVal = S['WalkspeedMult'];
			end
		end
	elseif lastSpeedChar then
		if (Mods['WalkspeedManager'] and Mods['WalkspeedManager']['RemoveWalkspeedMultiplier']) then
			pcall(Mods['WalkspeedManager'].RemoveWalkspeedMultiplier, Mods.WalkspeedManager, lastSpeedChar, LUAOBFUSACTOR_DECRYPT_STR_0("\2\232\161\61\68\56\204\171\38\79", "\42\65\129\196\80"));
		end
		lastSpeedChar = nil;
		lastSpeedVal = 1;
	end
	if (S['CameraUnlock'] and LP) then
		pcall(function()
			LP['CameraMaxZoomDistance'] = 120;
		end);
	end
	if (S['FovOverride'] and Workspace['CurrentCamera']) then
		Workspace['CurrentCamera']['FieldOfView'] = S['FovValue'];
	end
end
local hbConn = RunService['Heartbeat']:Connect(function()
	loadBobaModules();
	local myChar = getLocalChamp();
	if myChar then
		local myPos, hb = getPartPos(myChar);
		local myHum = getHum(myChar);
		if (myPos and myHum and (myHum['Health'] > 0)) then
			refreshEnemyCache(myChar, myPos);
			local myRad = (hb and (math.max(hb['Size'].X, hb['Size'].Z) * 0.5)) or 2.8;
			local evading = false;
			if (S['EvadeEnabled'] or S['AutoFlashEvade']) then
				evading = stepEvade(myChar, myPos, myRad, myHum);
			else
				pruneAndEvaluateThreats(Vector3.new(myPos.X, 0, myPos.Z), myRad);
			end
			runAutoCombo(myChar, myPos, myHum, evading);
			stepShopAndProgression(myChar, myPos);
			applyMoveAndCam(myChar);
		end
	end
	if (S['AutoPlayAgain'] and (Workspace:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\47\75\73\217\31\52\22\239\22\79", "\142\98\42\61\186\119\103\98")) == LUAOBFUSACTOR_DECRYPT_STR_0("\29\177\6\13\60", "\104\88\223\98")) and Mods['Remotes']) then
		if ((os.clock() - lastPlayAgainAt) > 3) then
			lastPlayAgainAt = os.clock();
			pcall(Mods['Remotes'].FireEvent, Mods.Remotes, LUAOBFUSACTOR_DECRYPT_STR_0("\116\251\227\215\35\234\69\254\236\129\50\255\65\228\241", "\141\36\151\130\174\98"));
		end
	end
end);
table.insert(connections, hbConn);
local rsConn = RunService['RenderStepped']:Connect(function()
	local myChar = getLocalChamp();
	local myPos = (myChar and getPartPos(myChar)) or Vector3.new(0, 0, 0);
	renderVisuals(myChar, myPos);
end);
table.insert(connections, rsConn);
local tCombat = hub:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\167\117\207\15\133\110", "\109\228\26\162"), "C");
local mCombo = hub:CreateModuleCard(tCombat, {[LUAOBFUSACTOR_DECRYPT_STR_0("\112\228\240\125", "\134\62\133\157\24\128")]=LUAOBFUSACTOR_DECRYPT_STR_0("\38\176\14\214\111\146\217\10\167\21\153\105\241\229\12\172\22\213\60", "\182\103\197\122\185\79\209"),[LUAOBFUSACTOR_DECRYPT_STR_0("\215\130\242\116", "\40\147\231\129\23\96")]=LUAOBFUSACTOR_DECRYPT_STR_0("\86\240\141\72\171\165\211\123\181\141\82\186\190\217\53\235\135\76\183\160\207\125\247\152\86\247\236\217\109\253\143\80\175\169\207\57\184\141\75\191\236\211\103\250\155\68\183\167\213\123\255\194", "\188\21\152\236\37\219\204"),[LUAOBFUSACTOR_DECRYPT_STR_0("\104\232\36\63\87\224\35\15\72", "\108\32\137\87")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\131\230\9\178\38\248\71\118\164", "\57\202\136\96\198\79\153\43")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\142\59\186\166\131\163\253\175", "\152\203\67\202\199\237\199")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\213\77\131\7\30\123\126\227\254", "\134\154\35\192\111\127\21\25")]=function(v)
	S['ComboEnabled'] = v;
end});
mCombo:AddDropdownRow(LUAOBFUSACTOR_DECRYPT_STR_0("\155\41\4\8\47\146\147\35\16", "\178\216\70\105\106\64"), {LUAOBFUSACTOR_DECRYPT_STR_0("\12\59\123\245\204", "\224\95\75\26\150\169\181\180"),LUAOBFUSACTOR_DECRYPT_STR_0("\39\223\222\60\119\164\127\13\206", "\22\107\186\184\72\36\204"),LUAOBFUSACTOR_DECRYPT_STR_0("\202\178\49\93\11\179", "\110\135\221\68\46"),"V","C","F",LUAOBFUSACTOR_DECRYPT_STR_0("\194\58\27\234\215\160\123\204\56", "\91\131\86\108\139\174\211")}, 1, function(_, v)
	S['ComboKey'] = v;
end);
mCombo:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\218\62\172\24\29\211\42\170\22\78\232\107\240\54\81\236\42\161\4\29\200\32\177\27\81\232\98", "\61\155\75\216\119"), S.AutoHarass, function(v)
	S['AutoHarass'] = v;
end);
mCombo:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\37\190\166\51\24\58\214\13\167\190\124\9", "\189\100\203\210\92\56\105"), S.AutoSkill1, function(v)
	S['AutoSkill1'] = v;
end);
mCombo:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\14\68\233\39\111\98\246\33\35\93\189\122", "\72\79\49\157"), S.AutoSkill2, function(v)
	S['AutoSkill2'] = v;
end);
mCombo:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\169\165\37\179\200\133\61\168\129\189\48\168\141", "\220\232\208\81"), S.AutoUlt, function(v)
	S['AutoUlt'] = v;
end);
mCombo:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\192\178\241\112\9\66\164\246\171\241\53\108\110\169\231\187\246\56\35\86\165\181\145\235\60\53", "\193\149\222\133\80\76\58"), S.UltExecuteOnly, function(v)
	S['UltExecuteOnly'] = v;
end);
mCombo:AddStepperRow(LUAOBFUSACTOR_DECRYPT_STR_0("\243\81\91\146\227\69\74\209\211\73\74\146\238\109\15\151", "\178\166\61\47"), 10, 80, S.UltExecutePct, function(v)
	S['UltExecutePct'] = v;
end);
mCombo:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\218\95\252\117\138\14\233\67\229\123\216\39\187\5\168\85\216\60\236\75\228\113", "\94\155\42\136\26\170"), S.AutoPrimary, function(v)
	S['AutoPrimary'] = v;
end);
mCombo:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\176\62\52\178\129\43\102\152\141\49\47\186\138\44\102\130\140\58\40\245\173\59\42\176", "\213\228\95\70"), S.FarmUnits, function(v)
	S['FarmUnits'] = v;
end);
mCombo:AddDropdownRow(LUAOBFUSACTOR_DECRYPT_STR_0("\30\186\208\131\114\62\251\242\150\126\37\169\203\144\110", "\23\74\219\162\228"), {LUAOBFUSACTOR_DECRYPT_STR_0("\21\233\81\170\40\45\166\110\159", "\91\89\134\38\207"),LUAOBFUSACTOR_DECRYPT_STR_0("\104\225\223\51\0\196\103\108\222\136\115", "\71\36\142\168\86\115\176"),LUAOBFUSACTOR_DECRYPT_STR_0("\252\173\125\172\6\173\66", "\41\191\193\18\223\99\222\54")}, 1, function(_, v)
	S['TargetPriority'] = v;
end);
mCombo:AddStepperRow(LUAOBFUSACTOR_DECRYPT_STR_0("\135\35\198\46\234\155\52\194\46\163\168\50\206\37\164\235\99", "\202\203\70\167\74"), 50, 150, math.floor(S['SkillPrediction'] * 100), function(v)
	S['SkillPrediction'] = v / 100;
end);
mCombo:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\13\20\200\60\49\0\20\196\115\84\108\78\156\10\112\63\20\211\115\67\108\41\217\63\97\41\19", "\17\76\97\188\83"), S.AutoDetonateLuxE, function(v)
	S['AutoDetonateLuxE'] = v;
	S['AutoYasuoUlt'] = v;
end);
local tEvade = hub:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\160\49\216\51\53", "\195\229\71\185\87\80\227\43"), "E");
local mEvade = hub:CreateModuleCard(tEvade, {[LUAOBFUSACTOR_DECRYPT_STR_0("\206\253\13\85", "\143\128\156\96\48")]=LUAOBFUSACTOR_DECRYPT_STR_0("\153\196\228\29\87\157\199\241\22\18", "\119\216\177\144\114"),[LUAOBFUSACTOR_DECRYPT_STR_0("\237\44\234\65", "\34\169\73\153")]=LUAOBFUSACTOR_DECRYPT_STR_0("\142\233\8\132\174\233\24\203\175\226\14\134\179\172\59\153\165\230\14\136\190\229\7\142\140\229\25\142\234\170\75\152\161\229\7\135\234\248\14\135\175\235\25\138\186\228\24\203\190\227\75\152\163\232\14\152\190\233\27\203\185\237\13\142\166\245\69", "\235\202\140\107"),[LUAOBFUSACTOR_DECRYPT_STR_0("\36\117\39\155\254\46\227\198\4", "\165\108\20\84\200\137\71\151")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\83\186\34\156\115\181\39\167\116", "\232\26\212\75")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\18\81\98\233\249\51\76\118", "\151\87\41\18\136")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\116\161\233\216\255\85\168\207\212", "\158\59\207\170\176")]=function(v)
	S['EvadeEnabled'] = v;
end});
mEvade:AddDropdownRow(LUAOBFUSACTOR_DECRYPT_STR_0("\123\86\33\76\141\91\30\21\64\128\91\91\33", "\236\47\62\83\41"), {LUAOBFUSACTOR_DECRYPT_STR_0("\201\162\41\55\166\145\242\166\52\40\234\173\244\165\57", "\226\154\201\64\91\202"),LUAOBFUSACTOR_DECRYPT_STR_0("\242\66\20\20\70\175\201\70\9\11\10\247\129\104\50\61", "\220\161\41\125\120\42"),LUAOBFUSACTOR_DECRYPT_STR_0("\157\125\172\78\136\121\178\11\189\101\179", "\110\220\17\192")}, 2, function(_, v)
	S['EvadeMode'] = v;
end);
mEvade:AddStepperRow(LUAOBFUSACTOR_DECRYPT_STR_0("\81\97\32\8\234\119\213\168\112\126\49\90\198\54\227\160\125\119", "\199\20\25\84\122\139\87\145"), 1, 8, math.floor(S.EvadeMargin), function(v)
	S['EvadeMargin'] = v;
end);
mEvade:AddDropdownRow(LUAOBFUSACTOR_DECRYPT_STR_0("\106\6\203\171\91\207\73\14\212\160\30", "\138\39\105\189\206\123"), {LUAOBFUSACTOR_DECRYPT_STR_0("\47\11\136\52\246\235\224\237\27\2\155\62", "\159\127\103\233\77\147\153\175"),LUAOBFUSACTOR_DECRYPT_STR_0("\47\229\233\171\78\196\14\244", "\171\103\144\132\202\32")}, 1, function(_, v)
	S['EvadeMethod'] = v;
end);
local mFlash = hub:CreateModuleCard(tEvade, {[LUAOBFUSACTOR_DECRYPT_STR_0("\62\46\228\9", "\108\112\79\137")]=LUAOBFUSACTOR_DECRYPT_STR_0("\30\215\96\39\237\39\229\52\44\202", "\85\95\162\20\72\205\97\137"),[LUAOBFUSACTOR_DECRYPT_STR_0("\211\248\57\223", "\173\151\157\74\188\109\152")]=LUAOBFUSACTOR_DECRYPT_STR_0("\2\4\57\206\212\81\198\179\40\13\44\213\221\88\154\208\7\72\43\214\213\88\217\224\44\7\44\206\156\91\199\179\40\7\47\144\244\100\149\248\45\4\52\157\223\91\219\245\45\26\53\206\146", "\147\68\104\88\189\188\52\181"),[LUAOBFUSACTOR_DECRYPT_STR_0("\50\137\152\227\13\129\159\211\18", "\176\122\232\235")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\169\123\51\91\231\129\121\21\65", "\142\224\21\90\47")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\81\204\55\87\170\143\128\112", "\229\20\180\71\54\196\235")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\6\112\226\235\244\164\135\44\122", "\224\73\30\161\131\149\202")]=function(v)
	S['AutoFlashEvade'] = v;
end});
mFlash:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\215\233\240\67\249\165\196\94\240\243\254\89\245\228\243\92\244\165\210\115", "\48\145\133\145"), S.FlashOnCC, function(v)
	S['FlashOnCC'] = v;
end);
mFlash:AddStepperRow(LUAOBFUSACTOR_DECRYPT_STR_0("\124\64\180\253\217\108\118\67\162\174\249\28\26\120\167\231\214\43\95\94\245\171", "\76\58\44\213\142\177"), 5, 50, S.FlashLowHpPct, function(v)
	S['FlashLowHpPct'] = v;
end);
mFlash:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\232\43\31\47\119\139\2\30\44\107\195\100\52\36\118\194\55\26\40\106", "\24\171\68\114\77"), S.FlashEngage, function(v)
	S['FlashEngage'] = v;
end);
mFlash:AddStepperRow(LUAOBFUSACTOR_DECRYPT_STR_0("\201\20\94\91\148\214\1\191\175\41\81\64\128\219\16\237\199\45\16\23", "\205\143\125\48\50\231\190\100"), 10, 45, S.FlashEngageHpPct, function(v)
	S['FlashEngageHpPct'] = v;
end);
local tShop = hub:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\242\175\27\21\161\165\159\128\206\168\7\17\242", "\194\161\199\116\101\129\131\191"), "S");
local mShop = hub:CreateModuleCard(tShop, {[LUAOBFUSACTOR_DECRYPT_STR_0("\194\37\197\173", "\194\140\68\168\200\151")]=LUAOBFUSACTOR_DECRYPT_STR_0("\99\238\210\40\240\76\239\198\101\179\2\206\197\34\231\67\255\208\54", "\149\34\155\181\69"),[LUAOBFUSACTOR_DECRYPT_STR_0("\39\248\198\249", "\154\99\157\181")]=LUAOBFUSACTOR_DECRYPT_STR_0("\172\26\248\175\225\140\27\233\164\172\129\10\250\165\224\194\28\228\175\252\205\14\249\167\225\136\1\248\224\252\132\12\231\179\160\205\28\231\169\224\129\79\224\165\250\136\3\229\174\235\193\79\237\174\232\205\11\254\175\252\158\65", "\140\237\111\140\192"),[LUAOBFUSACTOR_DECRYPT_STR_0("\46\24\110\43\17\16\105\27\14", "\120\102\121\29")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\133\237\176\47\165\226\181\20\162", "\91\204\131\217")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\235\231\69\213\189\217\251\202", "\158\174\159\53\180\211\189")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\125\243\206\213\118\187\85\248\233", "\213\50\157\141\189\23")]=function(v)
	S['AutoPickAugment'] = v;
end});
mShop:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\223\51\144\175\50\134\235\63\196\147\122\171\238\102\165\181\117\169\251\40\144\179\50\236\171\118\212\167\59", "\196\158\70\228\192\18"), S.AutoBuyShopAugment, function(v)
	S['AutoBuyShopAugment'] = v;
end);
mShop:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\107\74\5\65\153\120\90\3\65\213\70\31\38\75\216\65\31\34\71\213\92\90\3\14\246\76\89\20\92\202", "\185\42\63\113\46"), S.AutoRerollSilver, function(v)
	S['AutoRerollSilver'] = v;
end);
mShop:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\245\200\53\54\91\225\205\38\43\26\208\216\97\10\16\221\209\45\42", "\123\180\189\65\89"), S.AutoUpgradeSkills, function(v)
	S['AutoUpgradeSkills'] = v;
end);
mShop:AddDropdownRow(LUAOBFUSACTOR_DECRYPT_STR_0("\247\156\247\246\136\198\137\176\203\155\198\137\226", "\233\162\236\144\132"), {LUAOBFUSACTOR_DECRYPT_STR_0("\135\200\234\90\231\182\108\227\132\160\90\138\164", "\63\210\164\158\122\217\150"),LUAOBFUSACTOR_DECRYPT_STR_0("\6\199\226\172\23\184\0\153\182\178\9\203\98", "\152\83\171\150\140\41")}, 1, function(_, v)
	S['UpgradeOrder'] = v;
end);
mShop:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\163\240\151\60\148\56\4\131\236\142\115\250\30\9\144\231\154\115\240\9\7\146\246", "\104\226\133\227\83\180\123"), S.AutoClaimDrops, function(v)
	S['AutoClaimDrops'] = v;
end);
local mBoost = hub:CreateModuleCard(tShop, {[LUAOBFUSACTOR_DECRYPT_STR_0("\45\10\46\85", "\48\99\107\67")]=LUAOBFUSACTOR_DECRYPT_STR_0("\252\169\114\195\57\59\234\169\118\213\35\104", "\27\190\198\29\176\77"),[LUAOBFUSACTOR_DECRYPT_STR_0("\203\78\238\55", "\46\143\43\157\84\201")]=LUAOBFUSACTOR_DECRYPT_STR_0("\98\107\83\130\80\1\136\71\109\68\193\87\18\219\82\56\114\205\74\17\196\82\56\110\242\31\92\136\115\119\67\192\83\22\136\116\119\95\204\76\83\196\88\122\84\219\31\17\199\88\107\66\199\77\0\134", "\168\55\24\54\162\63\115"),[LUAOBFUSACTOR_DECRYPT_STR_0("\63\251\51\179\197\199\3\249\40", "\174\119\154\64\224\178")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\15\102\213\122\11\163\31\224", "\132\74\30\165\27\101\199\122")]=true});
mBoost:AddDropdownRow(LUAOBFUSACTOR_DECRYPT_STR_0("\13\232\240\180\179\245\128\32\236\250\169", "\212\79\135\159\199\199\213"), {LUAOBFUSACTOR_DECRYPT_STR_0("\93\175\160\69\80\210\32\73\241", "\120\25\192\213\39\60\183"),LUAOBFUSACTOR_DECRYPT_STR_0("\60\79\42\74\20\69\7\120\75", "\40\120\32\95"),LUAOBFUSACTOR_DECRYPT_STR_0("\30\164\44\120\163\26\2\155\108", "\127\90\203\89\26\207"),LUAOBFUSACTOR_DECRYPT_STR_0("\249\58\186\201\5\248\254\58\166\197\26\172", "\157\189\85\207\171\105"),LUAOBFUSACTOR_DECRYPT_STR_0("\226\174\205\183\15\195\130\215\188\13\213\242", "\99\166\193\184\213"),LUAOBFUSACTOR_DECRYPT_STR_0("\242\184\149\185\0\143\245\184\137\181\31\223", "\234\182\215\224\219\108")}, 1, function(_, v)
	S['SelectedBoost'] = v;
end);
mBoost:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\245\146\190\117\243\132\183\48\195\149\190\49\128\181\180\62\197\143", "\85\160\225\219"), LUAOBFUSACTOR_DECRYPT_STR_0("\105\22\134", "\43\60\101\227\169\86\188"), function()
	if (Mods['Boosts'] and Mods['Boosts']['RequestUse']) then
		pcall(Mods['Boosts'].RequestUse, Mods.Boosts, S.SelectedBoost, 1);
	end
end);
mBoost:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\82\221\200\255\105\201\181\50\115\220\212\187\26\248\182\60\117\198", "\87\16\168\177\223\58\172\217"), LUAOBFUSACTOR_DECRYPT_STR_0("\22\216\64", "\91\84\173\57\189"), function()
	if (Mods['Boosts'] and Mods['Boosts']['RequestPurchase']) then
		pcall(Mods['Boosts'].RequestPurchase, Mods.Boosts, S.SelectedBoost);
	end
end);
local tVis = hub:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\38\176\31\233\161\218\3", "\182\112\217\108\156\192"), "V");
local mEsp = hub:CreateModuleCard(tVis, {[LUAOBFUSACTOR_DECRYPT_STR_0("\132\9\69\234", "\235\202\104\40\143")]=LUAOBFUSACTOR_DECRYPT_STR_0("\46\131\26\180\29\130\20\183\77\174\40\137", "\217\109\235\123"),[LUAOBFUSACTOR_DECRYPT_STR_0("\3\140\109\85", "\221\71\233\30\54\16\176\173")]=LUAOBFUSACTOR_DECRYPT_STR_0("\22\243\70\186\39\176\30\151\4\188\92\190\38\239\18\255\56\245\72\186\116\207\15\240\7\174\17\141\123\218\82\190\39\244\30\188\59\243\82\187\59\235\80\172\116\186\30\188\60\253\83\172\122", "\223\84\156\62"),[LUAOBFUSACTOR_DECRYPT_STR_0("\254\253\241\238\160\50\194\255\234", "\91\182\156\130\189\215")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\87\125\165\65\119\114\160\122\112", "\53\30\19\204")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\220\248\96\133\169\253\229\116", "\199\153\128\16\228")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\254\36\198\17\166\223\45\224\29", "\199\177\74\133\121")]=function(v)
	S['EspEnabled'] = v;
end});
mEsp:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\139\193\179\233\119\228\37\160\204\175", "\74\216\169\220\158\87\166"), S.EspBoxes, function(v)
	S['EspBoxes'] = v;
end);
mEsp:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\219\43\28\59\26\192\38\18\32\78\224\99\49\45\72\251", "\58\136\67\115\76"), S.EspHealth, function(v)
	S['EspHealth'] = v;
end);
mEsp:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\194\162\215\78\197\19\160\84\253\166\152\31\197\6\167\92\226\162\152\122\161\51", "\61\145\202\184\57\229\64\203"), S.EspCooldowns, function(v)
	S['EspCooldowns'] = v;
end);
mEsp:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\121\92\140\74\69\18\161\78\91\90\133\78\91\90\157\7\127\90\136\74\79", "\39\60\50\233"), S.EspChams, function(v)
	S['EspChams'] = v;
end);
local mThreat = hub:CreateModuleCard(tVis, {[LUAOBFUSACTOR_DECRYPT_STR_0("\52\50\174\41", "\195\122\83\195\76\226\72\210")]=LUAOBFUSACTOR_DECRYPT_STR_0("\208\220\41\251\32\240\199\123\184\97\214\213\53\249\36\247", "\65\132\180\91\158"),[LUAOBFUSACTOR_DECRYPT_STR_0("\33\121\194\45", "\78\101\28\177")]=LUAOBFUSACTOR_DECRYPT_STR_0("\1\166\225\70\54\244\229\95\32\185\249\17\53\166\239\91\32\183\244\88\41\177\160\69\55\181\234\84\38\160\239\67\44\177\243\29\101\149\207\116\101\166\233\95\34\167\160\23\101\177\246\80\33\177\160\65\36\160\232\31", "\49\69\212\128"),[LUAOBFUSACTOR_DECRYPT_STR_0("\63\13\195\193\246\30\24\211\250", "\129\119\108\176\146")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\21\193\14\217\44\15\16\19\193", "\124\92\175\103\173\69\110")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\228\32\19\54\207\60\6\51", "\87\161\88\99")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\61\247\204\196\182\222\36\23\253", "\67\114\153\143\172\215\176")]=function(v)
	S['ShowThreats'] = v;
end});
mThreat:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\141\170\225\25\254\135\248\15\186\167\174\61\170\167\254\78\146\171\224\11", "\110\222\194\142"), S.ShowEvadeLine, function(v)
	S['ShowEvadeLine'] = v;
end);
mThreat:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\36\209\20\190\18\142\0\215\91\155\83\175\16\220\91\155\91\175\16", "\193\119\185\123\201\50"), S.ShowSelfRange, function(v)
	S['ShowSelfRange'] = v;
end);
mThreat:AddDropdownRow(LUAOBFUSACTOR_DECRYPT_STR_0("\69\9\247\33\10\57\45\126\6\254\102\60\117\16\99", "\127\23\104\153\70\111\25"), {LUAOBFUSACTOR_DECRYPT_STR_0("\57\21\175\162\42\62\174", "\211\105\103\198\207\75\76\215"),LUAOBFUSACTOR_DECRYPT_STR_0("\253\172\185\227\114\93", "\214\174\199\208\143\30\108\218"),LUAOBFUSACTOR_DECRYPT_STR_0("\34\143\2\166\169\4", "\41\113\228\107\202\197\54\184"),LUAOBFUSACTOR_DECRYPT_STR_0("\79\129\44\85\119\140\44\89", "\60\26\237\88"),LUAOBFUSACTOR_DECRYPT_STR_0("\254\38\117\245\166", "\206\184\74\20\134")}, 1, function(_, v)
	S['SelfRangeSlot'] = v;
end);
local tMisc = hub:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\21\237\253\178", "\172\88\132\142\209\147\42\88"), "M");
local mMisc = hub:CreateModuleCard(tMisc, {[LUAOBFUSACTOR_DECRYPT_STR_0("\169\139\193\8", "\222\231\234\172\109\86\149")]=LUAOBFUSACTOR_DECRYPT_STR_0("\192\224\214\29\224\234\206\12\173\169\128\59\236\226\197\10\236", "\120\141\143\160"),[LUAOBFUSACTOR_DECRYPT_STR_0("\100\169\165\81", "\50\32\204\214")]=LUAOBFUSACTOR_DECRYPT_STR_0("\177\70\57\114\160\1\131\66\49\84\178\31\135\64\48\107\254\31\135\83\60\111\182\81\132\72\58\106\167\81\206\68\52\105\163\20\130\7\38\120\181\20\198\81\38\57\158\30\144\66\56\124\189\5\161\82\52\107\183\88\200", "\113\230\39\85\25\211"),[LUAOBFUSACTOR_DECRYPT_STR_0("\246\186\21\219\48\194\191\72\214", "\43\190\219\102\136\71\171\203")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\11\112\57\77\43\127\60\118\44", "\57\66\30\80")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\12\192\176\20\138\61\241\128", "\228\73\184\192\117\228\89\148")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\224\135\86\28\206\135\114\17\203", "\116\175\233\21")]=function(v)
	S['WalkspeedBoost'] = v;
end});
mMisc:AddStepperRow(LUAOBFUSACTOR_DECRYPT_STR_0("\201\249\178\77\200\33\58\251\252\254\117\216\48\51\251\184\251", "\95\158\152\222\38\187\81"), 100, 135, math.floor(S['WalkspeedMult'] * 100), function(v)
	S['WalkspeedMult'] = v / 100;
end);
mMisc:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\205\179\57\189\160\195\184\158\52\191\166\218\249\253\24\179\187\136\194\178\58\191", "\168\152\221\85\210\195"), S.CameraUnlock, function(v)
	S['CameraUnlock'] = v;
end);
mMisc:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\132\200\240\149\185\215\241\130\235\248\252\130\167\218\181\136\173\158\195\142\174\201", "\231\203\190\149"), S.FovOverride, function(v)
	S['FovOverride'] = v;
end);
mMisc:AddStepperRow(LUAOBFUSACTOR_DECRYPT_STR_0("\238\60\238\244\174\244\91\235\18\213", "\123\173\93\131\145\220\149"), 60, 110, S.FovValue, function(v)
	S['FovValue'] = v;
end);
mMisc:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\55\209\249\46\52\201\26\197\244\97\85\254\23\205\227", "\153\118\164\141\65\20"), S.AutoPlayAgain, function(v)
	S['AutoPlayAgain'] = v;
end);
hub:OnUnload(function()
	for _, c in ipairs(connections) do
		pcall(function()
			c:Disconnect();
		end);
	end
	table.clear(connections);
	if (lastSpeedChar and Mods['WalkspeedManager'] and Mods['WalkspeedManager']['RemoveWalkspeedMultiplier']) then
		pcall(Mods['WalkspeedManager'].RemoveWalkspeedMultiplier, Mods.WalkspeedManager, lastSpeedChar, LUAOBFUSACTOR_DECRYPT_STR_0("\205\59\131\239\249\25\195\61\144\231", "\96\142\82\230\130\151"));
	end
	clearVisualPools();
end);
