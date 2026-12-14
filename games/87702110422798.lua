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
local Services = {[LUAOBFUSACTOR_DECRYPT_STR_0("\225\207\218\60\227\169\212", "\126\177\163\187\69\134\219\167")]=game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\19\193\43\220\249\49\222", "\156\67\173\74\165")),[LUAOBFUSACTOR_DECRYPT_STR_0("\6\162\71\37\185\52\80\61\180\76", "\38\84\215\41\118\220\70")]=game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\98\3\44\33\251\66\0\43\17\251", "\158\48\118\66\114")),[LUAOBFUSACTOR_DECRYPT_STR_0("\156\43\2\61\96\181\250\168\33", "\155\203\68\112\86\19\197")]=game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\113\210\36\247\83\104\228\251\67", "\152\38\189\86\156\32\24\133")),[LUAOBFUSACTOR_DECRYPT_STR_0("\206\82\183\74\245\84\166\82\249\83\148\82\243\69\166\65\249", "\38\156\55\199")]=game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\154\120\108\36\26\119\251\87\173\121\79\60\28\102\251\68\173", "\35\200\29\28\72\115\20\154")),[LUAOBFUSACTOR_DECRYPT_STR_0("\44\172\212\205\164\34\36\12\171\226\218\159\58\61\26\186", "\84\121\223\177\191\237\76")]=game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\142\69\204\178\19\94\32\212\175\101\204\178\44\89\51\196", "\161\219\54\169\192\90\48\80")),[LUAOBFUSACTOR_DECRYPT_STR_0("\106\77\18\32\110\87\9", "\69\41\34\96")]=game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\159\204\197\15\37\62\181", "\75\220\163\183\106\98")),[LUAOBFUSACTOR_DECRYPT_STR_0("\52\179\153\35\204\3\182\190\36\220\16", "\185\98\218\235\87")]=nil};
pcall(function()
	Services['VirtualUser'] = game:GetService(LUAOBFUSACTOR_DECRYPT_STR_0("\253\53\53\242\203\171\199\9\52\227\204", "\202\171\92\71\134\190"));
end);
local LocalPlayer = Services['Players']['LocalPlayer'];
if not LocalPlayer then
	return;
end
local CONFIG = {[LUAOBFUSACTOR_DECRYPT_STR_0("\25\205\45\139\44\232\40", "\232\73\161\76")]=87702110422798,[LUAOBFUSACTOR_DECRYPT_STR_0("\137\220\82\82\60\186\202\71", "\126\219\185\34\61")]=LUAOBFUSACTOR_DECRYPT_STR_0("\4\218\74\98\109\45\188\168\30\207\73\60\121\126\231\239\25\204\75\97\123\101\240\232\2\218\91\124\106\57\240\232\1\129\93\123\123\122\253\254\27\218\88\61\125\126\246\234\2\215\19\118\119\100\231\168\1\207\87\124\49", "\135\108\174\62\18\30\23\147"),[LUAOBFUSACTOR_DECRYPT_STR_0("\145\251\37\222\22\170\10", "\167\214\137\74\171\120\206\83")]=36836.57,[LUAOBFUSACTOR_DECRYPT_STR_0("\184\241\52\88\213\174\133\200", "\199\235\144\82\61\152")]=60,[LUAOBFUSACTOR_DECRYPT_STR_0("\61\25\183\46\42\31\183\17", "\75\103\118\217")]=-63,[LUAOBFUSACTOR_DECRYPT_STR_0("\253\91\126\17\148\31\223\110", "\126\167\52\16\116\217")]=87,[LUAOBFUSACTOR_DECRYPT_STR_0("\251\47\38\133\135\13\243\216\22", "\156\168\78\64\224\212\121")]=66,[LUAOBFUSACTOR_DECRYPT_STR_0("\42\225\171\221\19\235\183\234\8\234\162\203\53\239\161\199\18\253", "\174\103\142\197")]=26,[LUAOBFUSACTOR_DECRYPT_STR_0("\123\39\81\43\49\91\234\117\32\94\43\44\80\255\100\41\91\49\48\77", "\152\54\72\63\88\69\62")]=42,[LUAOBFUSACTOR_DECRYPT_STR_0("\231\199\239\82\253\202\250\89\198\210\239\80", "\60\180\164\142")]=0.2,[LUAOBFUSACTOR_DECRYPT_STR_0("\117\95\29\5\40\226\2\113\74\0\36\52", "\114\56\62\101\73\71\141")]=150,[LUAOBFUSACTOR_DECRYPT_STR_0("\138\232\201\205\172\240\244\214\188\236\201", "\164\216\137\187")]={[LUAOBFUSACTOR_DECRYPT_STR_0("\241\233\60\191\169\240", "\107\178\134\81\210\198\158")]=1,[LUAOBFUSACTOR_DECRYPT_STR_0("\13\0\129\201\167\53\1\140", "\202\88\110\226\166")]=2,[LUAOBFUSACTOR_DECRYPT_STR_0("\241\14\144\242", "\170\163\111\226\151")]=3,[LUAOBFUSACTOR_DECRYPT_STR_0("\52\32\187\59", "\73\113\80\210\88\46\87")]=4,[LUAOBFUSACTOR_DECRYPT_STR_0("\173\41\202\23\233\133\45\223\11", "\135\225\76\173\114")]=5,[LUAOBFUSACTOR_DECRYPT_STR_0("\55\244\172\184\165\190", "\199\122\141\216\208\204\221")]=6,[LUAOBFUSACTOR_DECRYPT_STR_0("\137\212\6\249\118\243", "\150\205\189\112\144\24")]=7,[LUAOBFUSACTOR_DECRYPT_STR_0("\6\139\172\65\13\139", "\112\69\228\223\44\100\232\113")]=8,[LUAOBFUSACTOR_DECRYPT_STR_0("\241\11\2\193\184\125\138", "\230\180\127\103\179\214\28")]=9,[LUAOBFUSACTOR_DECRYPT_STR_0("\191\0\92\84\225\85", "\128\236\101\63\38\132\33")]=10},[LUAOBFUSACTOR_DECRYPT_STR_0("\158\168\3\77\162\242\225\173\164\20\87", "\175\204\201\113\36\214\139")]={LUAOBFUSACTOR_DECRYPT_STR_0("\100\195\56\209\11\73", "\100\39\172\85\188"),LUAOBFUSACTOR_DECRYPT_STR_0("\152\118\186\143\62\160\119\183", "\83\205\24\217\224"),LUAOBFUSACTOR_DECRYPT_STR_0("\212\196\223\56", "\93\134\165\173"),LUAOBFUSACTOR_DECRYPT_STR_0("\155\226\200\193", "\30\222\146\161\162\90\174\210"),LUAOBFUSACTOR_DECRYPT_STR_0("\201\75\119\15\235\74\113\24\252", "\106\133\46\16"),LUAOBFUSACTOR_DECRYPT_STR_0("\117\57\103\244\83\67", "\32\56\64\19\156\58"),LUAOBFUSACTOR_DECRYPT_STR_0("\126\193\243\95\84\247", "\224\58\168\133\54\58\146"),LUAOBFUSACTOR_DECRYPT_STR_0("\122\89\88\240\124\133", "\107\57\54\43\157\21\230\231"),LUAOBFUSACTOR_DECRYPT_STR_0("\254\159\20\231\183\221\195", "\175\187\235\113\149\217\188"),LUAOBFUSACTOR_DECRYPT_STR_0("\15\170\130\94\230\109", "\24\92\207\225\44\131\25")}};
local function loadCoreUI()
	local env = (getgenv and getgenv()) or _G;
	local existing = env and env['CiemnyHubUI'];
	if ((type(existing) == LUAOBFUSACTOR_DECRYPT_STR_0("\95\210\186\64\30", "\29\43\179\216\44\123")) and existing['CreateHub']) then
		return existing;
	end
	local ok, src = pcall(function()
		return game:HttpGet(CONFIG['RepoBase'] .. LUAOBFUSACTOR_DECRYPT_STR_0("\190\214\50\73\242\204\41\2\177\204\33", "\44\221\185\64"), true);
	end);
	if (not ok or (type(src) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\18\243\90\86\125\6", "\19\97\135\40\63"))) then
		return nil;
	end
	local fn = loadstring(src);
	if (type(fn) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\168\73\61\56\59\56\161\82", "\81\206\60\83\91\79")) then
		return nil;
	end
	local resOk, ui = pcall(fn);
	if (resOk and (type(ui) == LUAOBFUSACTOR_DECRYPT_STR_0("\90\170\210\126\42", "\196\46\203\176\18\79\163\45"))) then
		return ui;
	end
	return nil;
end
local HubUI = loadCoreUI();
if not HubUI then
	warn(LUAOBFUSACTOR_DECRYPT_STR_0("\131\7\104\17\40\237\234\153\18\123\10\25\187\201\185\43\114\27\32\187\251\183\98\114\17\37\255\175\187\45\108\27\107\238\230\246\46\107\31", "\143\216\66\30\126\68\155"));
	return;
end
local env = (getgenv and getgenv()) or _G;
if env['__CiemnyEvolveAPetUnload'] then
	pcall(env.__CiemnyEvolveAPetUnload);
end
local function safeRequire(inst)
	if not inst then
		return nil;
	end
	local ok, mod = pcall(require, inst);
	if (ok and (type(mod) == LUAOBFUSACTOR_DECRYPT_STR_0("\190\201\15\199\192", "\129\202\168\109\171\165\195\183"))) then
		return mod;
	end
	return nil;
end
local Mods = {[LUAOBFUSACTOR_DECRYPT_STR_0("\12\93\35\207\209\6\237", "\134\66\56\87\184\190\116")]=safeRequire(Services['ReplicatedStorage']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\18\52\29\172\22\249\42", "\85\92\81\105\219\121\139\65")) and Services['ReplicatedStorage']['Network']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\211\182\68\82\115\205\246", "\191\157\211\48\37\28"))),[LUAOBFUSACTOR_DECRYPT_STR_0("\236\15\241\25\62", "\90\191\127\148\124")]=safeRequire(Services['ReplicatedStorage']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\95\134\35\18\75\130\60\1\113\132\43\4", "\119\24\231\78")) and Services['ReplicatedStorage']['GameServices']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\177\61\160\79\216", "\113\226\77\197\42\188\32"))),[LUAOBFUSACTOR_DECRYPT_STR_0("\28\4\225\188\46\44\251\187\63\5", "\213\90\118\148")]=safeRequire(Services['ReplicatedStorage']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\124\47\185\83\126\94\60\162\95\78\94\61", "\45\59\78\212\54")) and Services['ReplicatedStorage']['GameServices']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\54\68\150\130\146\20\162\254\21\69", "\144\112\54\227\235\230\78\205"))),[LUAOBFUSACTOR_DECRYPT_STR_0("\150\62\0\240\197\79\186\39\1", "\59\211\72\111\156\176")]=safeRequire(Services['ReplicatedStorage']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\105\134\238\40\125\130\241\59\71\132\230\62", "\77\46\231\131")) and Services['ReplicatedStorage']['GameServices']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\159\66\185\76\175\64\191\79\180", "\32\218\52\214"))),[LUAOBFUSACTOR_DECRYPT_STR_0("\122\5\52\169\245\189\76\86\66\59\48\172\245\181\87", "\58\46\119\81\200\145\208\37")]=safeRequire(Services['ReplicatedStorage']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\12\141\61\169\154\184\36\61\133\51\169\186", "\86\75\236\80\204\201\221")) and Services['ReplicatedStorage']['GameServices']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\70\83\114\132\250\134\123\77\123\169\255\143\118\68\101", "\235\18\33\23\229\158"))),[LUAOBFUSACTOR_DECRYPT_STR_0("\96\191\213\137\85\180\197\190\66\191\211", "\219\48\218\161")]=nil};
do
	local ps = LocalPlayer:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\212\125\125\80\222\93\211\231\99\117\89\207\92", "\128\132\17\28\41\187\47"));
	local gameDir = ps and ps:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\38\51\11\63", "\61\97\82\102\90"));
	local petsDir = gameDir and gameDir:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\156\43\191\88", "\105\204\78\203\43\167\55\126"));
	Mods['PetRenderer'] = safeRequire(petsDir and petsDir:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\149\175\55\44\22\10\195\84\183\175\49", "\49\197\202\67\126\115\100\167")));
end
if (type(Mods.FruitZones) == LUAOBFUSACTOR_DECRYPT_STR_0("\35\90\221\37\133", "\62\87\59\191\73\224\54")) then
	CONFIG['GroundY'] = tonumber(Mods['FruitZones'].GroundY) or CONFIG['GroundY'];
	CONFIG['SafeMinX'] = tonumber(Mods['FruitZones'].SafeMinX) or CONFIG['SafeMinX'];
	CONFIG['ZoneMinZ'] = tonumber(Mods['FruitZones'].MinZ) or CONFIG['ZoneMinZ'];
	CONFIG['ZoneMaxZ'] = tonumber(Mods['FruitZones'].MaxZ) or CONFIG['ZoneMaxZ'];
	CONFIG['SafeStopX'] = CONFIG['SafeMinX'] + 6;
end
local State = {[LUAOBFUSACTOR_DECRYPT_STR_0("\210\12\246\198\230\6\255\205", "\169\135\98\154")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\232\120\42\90\248\48\220\194\120\42\71", "\168\171\23\68\52\157\83")]={},[LUAOBFUSACTOR_DECRYPT_STR_0("\213\100\225\162\6\34\139\248\116\246\185\3\63\146\253\101\230", "\231\148\17\149\205\69\77")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\173\174\201\221\69\234\137\179\245\250\69\246\148\190\238\255\79", "\159\224\199\167\155\55")]=1,[LUAOBFUSACTOR_DECRYPT_STR_0("\212\252\48\222\242\240\40\229\248\225\48\214\209\225\41\219\227\224", "\178\151\147\92")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\175\242\64\62\23\79\110\188\248\94\33\29\66\123\128\219\94\39\27\88\105", "\26\236\157\44\82\114\44")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\11\56\218\82\46\15\194\90\33\43\248\84\36\61\193\94\56\61", "\59\74\78\181")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\4\196\78\85\135\55\212\91\94\190\44\221\86", "\211\69\177\58\58")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\150\240\109\250\202\199\182\236\116\218\251\201\164", "\171\215\133\25\149\137")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\192\221\38\245\204\60\253\75\236\251\34\255\234\52\222\77\237\220", "\34\129\168\82\154\143\80\156")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\164\167\39\4\122\65\133\137\144\50\9\81", "\233\229\210\83\107\40\46")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\224\87\38\217\39\212\91\16\215\7\216", "\101\161\34\82\182")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\197\4\87\220\218\224\155\28\233\31\80\234\194\203\134\54", "\78\136\109\57\158\187\130\226")]=1,[LUAOBFUSACTOR_DECRYPT_STR_0("\31\42\237\254\24\58\252\245\14\58\237\226", "\145\94\95\153")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\220\216\0\218\107\161\242\193\2\208\126\178\233\222", "\215\157\173\116\181\46")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\20\161\159\253\234\57\181\136\247\248\48\167\159", "\186\85\212\235\146")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\227\148\2\241\12\254\95\208\128\18\251\21\251\91\201", "\56\162\225\118\158\89\142")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\125\16\212\160\23\200\91\23\193\171\39\236\78\0\193\171\47\209\80\9", "\184\60\101\160\207\66")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\16\151\104\179\19\151\101\140\52\150\79\176\62\150", "\220\81\226\28")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\50\192\150\244\201\203\18\220\143\212\236\193\31\220\140\254\201\198\0\221", "\167\115\181\226\155\138")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\196\48\242\85\111\84\213\242", "\166\130\66\135\60\27\17")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\97\89\222\88\57\74\120\207\103\57\80\83\231\113\40", "\80\36\42\174\21")]=3,[LUAOBFUSACTOR_DECRYPT_STR_0("\99\31\57\105\90\21\37\95\93\0", "\26\46\112\87")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\137\47\170\109\186\173\96\167\169", "\212\217\67\203\20\223\223\37")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\137\157\173\215\190\162\190\215\168\159\161\214\191", "\178\218\237\200")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\149\160\245\196\185\184\209\209\186\190\213\192\179\176\226", "\176\214\213\134")]=32,[LUAOBFUSACTOR_DECRYPT_STR_0("\215\161\183\217\184\122\92\243\164\162\231\184\83\92\240", "\57\148\205\214\180\200\54")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\59\243\51\61\120\27\233\48\30\99\31\237", "\22\114\157\85\84")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\229\197\7\205\124\240\163", "\200\164\171\115\164\61\150")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\150\253\7\64\172\170\252\6\87\179\187\224\16", "\227\222\148\99\37")]=false};
local Cache = {[LUAOBFUSACTOR_DECRYPT_STR_0("\0\70\83\226\236\32\126\83\244\252\63", "\153\83\50\50\150")]=nil,[LUAOBFUSACTOR_DECRYPT_STR_0("\113\119\96\8\64\191\76\73\99\96\40\118\179\89", "\45\61\22\19\124\19\203")]=LUAOBFUSACTOR_DECRYPT_STR_0("\232\22\1\240", "\217\161\114\109\149\98\16"),[LUAOBFUSACTOR_DECRYPT_STR_0("\49\53\42\110\185\122\6\6\42\105\181\96\38\33\42\123\185\96", "\20\114\64\88\28\220")]=nil,[LUAOBFUSACTOR_DECRYPT_STR_0("\29\0\193\160\200\194\178\60\17\198\146\241\194\184", "\221\81\97\178\212\152\176")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\225\230\14\239\46\204\247\59\242\8\200", "\122\173\135\125\155")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\168\192\19\173\29\62\196\144\231\9\171\58", "\168\228\161\96\217\95\81")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\247\208\61\72\0\69\217\226\45\93\33", "\55\187\177\78\60\79")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\1\207\76\255\100\206\130\52\252\80\231\74", "\224\77\174\63\139\38\175")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\168\64\75\58\166\64\90\55\166\84\65", "\78\228\33\56")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\226\127\161\23\163\203\123\182", "\229\174\30\210\99")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\55\236\149\69\200\43\54\23\251\131", "\89\123\141\230\49\141\93")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\223\112\229\24\37\90\244\99\247\8\21", "\42\147\17\150\108\112")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\35\167\62\107\202\231\25\163\25\112", "\136\111\198\77\31\135")]=0,[LUAOBFUSACTOR_DECRYPT_STR_0("\38\12\161\87\168\232\3\158\3\5\172\101\173\225\18\173", "\201\98\105\199\54\221\132\119")]=nil,[LUAOBFUSACTOR_DECRYPT_STR_0("\159\30\150\40\22\16\191\169\63\143\46\22\38", "\204\217\108\227\65\98\85")]={},[LUAOBFUSACTOR_DECRYPT_STR_0("\115\204\251\246\56\197\76\230\230\245\31\204\81\215\230", "\160\62\163\149\133\76")]={},[LUAOBFUSACTOR_DECRYPT_STR_0("\230\172\12\54\198\196\133\30\63\240\218\175\25\60", "\163\182\192\109\79")]={},[LUAOBFUSACTOR_DECRYPT_STR_0("\4\35\14\196\252\58\33\47\210\247\39", "\149\84\70\96\160")]={}};
local HighlightFolder = Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\30\9\1\233\61\20", "\141\88\102\109"));
HighlightFolder['Name'] = LUAOBFUSACTOR_DECRYPT_STR_0("\150\114\250\79\50\52\82\201\191\90\205\120\14\46", "\161\211\51\170\16\122\93\53");
do
	local uiRoot = ((type(gethui) == LUAOBFUSACTOR_DECRYPT_STR_0("\253\187\188\43\239\167\189\38", "\72\155\206\210")) and gethui()) or Services['CoreGui'];
	local ok = pcall(function()
		HighlightFolder['Parent'] = uiRoot;
	end);
	if not ok then
		local pg = LocalPlayer:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\118\118\85\23\54\84\93\65\7", "\83\38\26\52\110"));
		if pg then
			HighlightFolder['Parent'] = pg;
		end
	end
end
local function makeDrawing(kind)
	if not Drawing then
		return nil;
	end
	local ok, obj = pcall(Drawing.new, kind);
	if (ok and obj) then
		return obj;
	end
	return nil;
end
local function fireNet(name, ...)
	if ((type(Mods.Network) == LUAOBFUSACTOR_DECRYPT_STR_0("\76\22\37\74\93", "\38\56\119\71")) and (type(Mods['Network'].FireServer) == LUAOBFUSACTOR_DECRYPT_STR_0("\245\250\86\213\49\95\252\225", "\54\147\143\56\182\69"))) then
		return pcall(Mods['Network'].FireServer, name, ...);
	end
	local ne = Services['ReplicatedStorage']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\248\132\235\94\208\196\138\218\95\218\216\149\236", "\191\182\225\159\41"));
	local re = ne and ne:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\25\23\37\90\159\130\231\61\23\38\65", "\162\75\114\72\53\235\231"));
	if re then
		return pcall(re.FireServer, re, name, ...);
	end
	return false;
end
local function triggerPrompt(pp)
	if ((typeof(pp) ~= LUAOBFUSACTOR_DECRYPT_STR_0("\165\50\87\246\82\12\143\57", "\98\236\92\36\130\51")) or not pp:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\148\11\3\162\76\165\188\36\189\41\30\181\72\184\161", "\80\196\121\108\218\37\200\213")) or not pp['Enabled']) then
		return false;
	end
	if (type(fireproximityprompt) == LUAOBFUSACTOR_DECRYPT_STR_0("\6\102\12\124\95\7\133\14", "\234\96\19\98\31\43\110")) then
		local ok = pcall(fireproximityprompt, pp);
		if ok then
			return true;
		end
	end
	pcall(function()
		pp:InputHoldBegin();
		task.delay(math.max(0.05, pp['HoldDuration'] or 0), function()
			if pp['Parent'] then
				pp:InputHoldEnd();
			end
		end);
	end);
	return true;
end
local function getMyCharacter()
	local char = LocalPlayer['Character'];
	if not char then
		return nil, nil, nil;
	end
	local hum = char:FindFirstChildOfClass(LUAOBFUSACTOR_DECRYPT_STR_0("\46\10\95\198\162\125\130\2", "\235\102\127\50\167\204\18"));
	local root = char:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\120\180\248\34\74\33\89\165\199\44\75\58\96\160\231\55", "\78\48\193\149\67\36"));
	if not (hum and root and (hum['Health'] > 0)) then
		return nil, nil, nil;
	end
	return char, hum, root;
end
local function getMyPlot()
	local plots = Services['Workspace']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\0\18\143\12\82", "\33\80\126\224\120"));
	if not plots then
		return nil;
	end
	for _, plot in ipairs(plots:GetChildren()) do
		local data = plot:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\200\169\23\197", "\60\140\200\99\164"));
		local owner = data and data:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\168\227\10\35\176", "\194\231\148\100\70"));
		if (owner and (owner['Value'] == LocalPlayer)) then
			return plot;
		end
	end
	return nil;
end
local lastMoveCheckAt, lastMoveCheckPos = 0, nil;
local function smartMoveTo(hum, root, destPos)
	local now = os.clock();
	if ((now - lastMoveCheckAt) >= 0.45) then
		if (lastMoveCheckPos and ((root['Position'] - lastMoveCheckPos)['Magnitude'] < 0.8)) then
			hum['Jump'] = true;
		end
		lastMoveCheckAt = now;
		lastMoveCheckPos = root['Position'];
	end
	local myPlot = getMyPlot();
	local bp = myPlot and myPlot:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\100\77\210\166\230\196\71\88\196", "\168\38\44\161\195\150"));
	if (bp and bp:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\162\253\145\115\0\233\164\2", "\118\224\156\226\22\80\136\214"))) then
		local gateX = bp['Position']['X'] - (bp['Size']['X'] * 0.5);
		local gateZ = bp['Position']['Z'];
		local halfZ = bp['Size']['Z'] * 0.5;
		local inPlot = (root['Position']['X'] > (gateX + 0.5)) and (root['Position']['X'] <= (bp['Position']['X'] + (bp['Size']['X'] * 0.5) + 1)) and (math.abs(root['Position']['Z'] - gateZ) <= (halfZ + 1));
		local destOut = (destPos['X'] < (gateX - 0.5)) or (math.abs(destPos['Z'] - gateZ) > halfZ);
		if (inPlot and destOut) then
			hum:MoveTo(Vector3.new(gateX - 5, root['Position'].Y, gateZ));
			return;
		end
	end
	hum:MoveTo(Vector3.new(destPos.X, root['Position'].Y, destPos.Z));
end
local function getMySpeedValue()
	if ((type(Mods.Speed) == LUAOBFUSACTOR_DECRYPT_STR_0("\86\239\91\140\71", "\224\34\142\57")) and (type(Mods['Speed'].GetSpeed) == LUAOBFUSACTOR_DECRYPT_STR_0("\216\178\203\222\103\248\82\0", "\110\190\199\165\189\19\145\61"))) then
		local ok, s = pcall(Mods['Speed'].GetSpeed, LocalPlayer);
		if (ok and (type(s) == LUAOBFUSACTOR_DECRYPT_STR_0("\212\254\122\234\142\213", "\167\186\139\23\136\235"))) then
			return s;
		end
	end
	local ls = LocalPlayer:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\22\176\137\9\31\167\155\25\27\161\155", "\109\122\213\232"));
	local spd = ls and ls:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\221\231\167\53\234", "\80\142\151\194"));
	if (spd and spd:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\45\211\122\78\6\212\65\77\15\211\114", "\44\99\166\23"))) then
		return spd['Value'];
	end
	return 0;
end
local function getLegitMaxWalkSpeed()
	if ((type(Mods.Speed) == LUAOBFUSACTOR_DECRYPT_STR_0("\104\246\43\58\54", "\196\28\151\73\86\83")) and (type(Mods['Speed'].ToWalkSpeed) == LUAOBFUSACTOR_DECRYPT_STR_0("\245\22\39\19\150\81\23\120", "\22\147\99\73\112\226\56\120"))) then
		local ok, ws = pcall(Mods['Speed'].ToWalkSpeed, getMySpeedValue());
		if (ok and (type(ws) == LUAOBFUSACTOR_DECRYPT_STR_0("\182\96\239\247\136\170", "\237\216\21\130\149"))) then
			return math.max(16, ws * 1.15);
		end
	end
	return 32;
end
local function getMaxUnlockedZoneX()
	local mySpeed = getMySpeedValue();
	local minAllowedX = CONFIG['SafeMinX'] - 100;
	if ((type(Mods.FruitZones) == LUAOBFUSACTOR_DECRYPT_STR_0("\150\79\93\83\181", "\62\226\46\63\63\208\169")) and (type(Mods['FruitZones'].Zones) == LUAOBFUSACTOR_DECRYPT_STR_0("\241\24\87\143\26", "\62\133\121\53\227\127\109\79"))) then
		minAllowedX = CONFIG['SafeMinX'];
		for _, zone in ipairs(Mods['FruitZones'].Zones) do
			if ((type(zone) == LUAOBFUSACTOR_DECRYPT_STR_0("\4\21\48\249\211", "\194\112\116\82\149\182\206")) and (type(zone.RequiredSpeed) == LUAOBFUSACTOR_DECRYPT_STR_0("\55\189\65\26\197\240", "\110\89\200\44\120\160\130")) and (mySpeed >= zone['RequiredSpeed'])) then
				if ((type(zone.MinX) == LUAOBFUSACTOR_DECRYPT_STR_0("\165\214\70\68\70\88", "\45\203\163\43\38\35\42\91")) and (zone['MinX'] < minAllowedX)) then
					minAllowedX = zone['MinX'];
				end
			end
		end
	end
	return minAllowedX;
end
local function isPositionInUnlockedZone(pos)
	if (pos['X'] >= CONFIG['SafeMinX']) then
		return true;
	end
	local minX = getMaxUnlockedZoneX();
	return (pos['X'] >= (minX + 1.5)) and (pos['Z'] >= (CONFIG['ZoneMinZ'] + 1.5)) and (pos['Z'] <= (CONFIG['ZoneMaxZ'] - 1.5));
end
local function getMonsterStatus()
	local monstersData = {};
	local sd = Services['ReplicatedStorage']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\225\128\206\53\130\187\112\211\145\221", "\52\178\229\188\67\231\201"));
	local mFolder = sd and sd:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\12\78\94\23\227\89\49\50", "\67\65\33\48\100\151\60"));
	if mFolder then
		for _, cfg in ipairs(mFolder:GetChildren()) do
			local sleep = cfg:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\236\235\171\221\227\214\233\169", "\147\191\135\206\184")) == true;
			local chaseUid = cfg:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\167\32\167\210\221\102\161\129\58\143\197", "\210\228\72\198\161\184\51"));
			local home = cfg:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\30\70\254\21", "\174\86\41\147\112\19"));
			monstersData[cfg['Name']] = {[LUAOBFUSACTOR_DECRYPT_STR_0("\85\1\128\14", "\203\59\96\237\107\69\111\113")]=cfg['Name'],[LUAOBFUSACTOR_DECRYPT_STR_0("\55\26\169\228\33\249\217\35", "\183\68\118\204\129\81\144")]=sleep,[LUAOBFUSACTOR_DECRYPT_STR_0("\13\165\113\247\2\140\9\128\117", "\226\110\205\16\132\107")]=(chaseUid == LocalPlayer['UserId']),[LUAOBFUSACTOR_DECRYPT_STR_0("\227\204\237\220", "\33\139\163\128\185")]=(((typeof(home) == LUAOBFUSACTOR_DECRYPT_STR_0("\97\93\7\202\88\74\87", "\190\55\56\100")) and home) or nil)};
		end
	end
	local visuals = {};
	local mv = Services['Workspace']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\123\160\50\13\7\230\225\96\166\47\11\18\239\224", "\147\54\207\92\126\115\131"));
	if mv then
		for _, mdl in ipairs(mv:GetChildren()) do
			if mdl:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\32\62\49\120\1", "\30\109\81\85\29\109")) then
				local ok, piv = pcall(mdl.GetPivot, mdl);
				if ok then
					table.insert(visuals, {[LUAOBFUSACTOR_DECRYPT_STR_0("\242\126\80\179\58", "\156\159\17\52\214\86\190")]=mdl,[LUAOBFUSACTOR_DECRYPT_STR_0("\190\224\174", "\220\206\143\221")]=piv['Position']});
				end
			end
		end
	end
	local list = {};
	for _, v in ipairs(visuals) do
		local matchedZone = nil;
		local bestDist = math['huge'];
		if ((type(Mods.FruitZones) == LUAOBFUSACTOR_DECRYPT_STR_0("\146\124\47\27\221", "\178\230\29\77\119\184\172")) and (type(Mods['FruitZones'].Zones) == LUAOBFUSACTOR_DECRYPT_STR_0("\225\191\8\23\114", "\152\149\222\106\123\23"))) then
			for _, z in ipairs(Mods['FruitZones'].Zones) do
				if ((v['pos']['X'] >= z['MinX']) and (v['pos']['X'] <= z['MaxX'])) then
					matchedZone = monstersData[z['Name']];
					break;
				end
			end
		end
		if not matchedZone then
			for _, md in pairs(monstersData) do
				if md['home'] then
					local d = (md['home'] - v['pos'])['Magnitude'];
					if (d < bestDist) then
						bestDist = d;
						matchedZone = md;
					end
				end
			end
		end
		table.insert(list, {[LUAOBFUSACTOR_DECRYPT_STR_0("\208\41\242\70\185", "\213\189\70\150\35")]=v['model'],[LUAOBFUSACTOR_DECRYPT_STR_0("\95\90\103", "\104\47\53\20")]=v['pos'],[LUAOBFUSACTOR_DECRYPT_STR_0("\173\77\140\25", "\111\195\44\225\124\220")]=((matchedZone and matchedZone['name']) or LUAOBFUSACTOR_DECRYPT_STR_0("\245\73\14\96\191\174\202", "\203\184\38\96\19\203")),[LUAOBFUSACTOR_DECRYPT_STR_0("\42\127\124\68\222\48\125\126", "\174\89\19\25\33")]=((matchedZone and matchedZone['sleeping']) or false),[LUAOBFUSACTOR_DECRYPT_STR_0("\44\26\83\93\254\137\12\2\23", "\107\79\114\50\46\151\231")]=((matchedZone and matchedZone['chasingMe']) or false)});
	end
	return list, monstersData;
end
local function isHazardNearby(pos, monsters)
	if not State['AvoidAwakeMonsters'] then
		return false, false;
	end
	for _, m in ipairs(monsters) do
		if not m['sleeping'] then
			local dist = (Vector2.new(pos.X, pos.Z) - Vector2.new(m['pos'].X, m['pos'].Z))['Magnitude'];
			if (m['chasingMe'] and (dist < CONFIG['MonsterChasingRadius'])) then
				return true, true;
			end
			if (dist < CONFIG['MonsterDodgeRadius']) then
				return true, false;
			end
		end
	end
	return false, false;
end
local function getRarityRank(rarityName)
	return CONFIG['RarityOrder'][tostring(rarityName or LUAOBFUSACTOR_DECRYPT_STR_0("\26\169\184\36\133\55", "\160\89\198\213\73\234\89\215"))] or 1;
end
local function selectBestFruit(myPos, monsters)
	local fruitsFolder = Services['Workspace']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\110\99\161\247\209\91", "\165\40\17\212\158"));
	if not fruitsFolder then
		return nil;
	end
	local minRank = State['MinFruitRarityIdx'];
	local best, bestScore = nil, -math['huge'];
	local scanned = 0;
	for _, child in ipairs(fruitsFolder:GetChildren()) do
		scanned = scanned + 1;
		if (scanned > CONFIG['MaxLoopItems']) then
			break;
		end
		if (child:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\199\216\27\54\22\228\203\28", "\70\133\185\104\83")) and (child['Name'] ~= LUAOBFUSACTOR_DECRYPT_STR_0("\52\76\71\36\192\7\102\72\37\221\12", "\169\100\37\36\74"))) then
			local pp = child:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\51\147\167\81\12\183\176\95\13\151\182", "\48\96\231\194")) or child:FindFirstChildWhichIsA(LUAOBFUSACTOR_DECRYPT_STR_0("\248\72\1\53\16\213\166\151\209\106\28\34\20\200\187", "\227\168\58\110\77\121\184\207"));
			if (pp and pp['Enabled']) then
				local ownerUid = child:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\84\43\177\69\163\238\98\160\105\21\187", "\197\27\92\223\32\209\187\17"));
				local isPersonal = ownerUid ~= nil;
				local allowedSource = (isPersonal and State['CollectPersonalFruits'] and ((ownerUid == LocalPlayer['UserId']) or State['CollectWorldFruits'])) or (not isPersonal and State['CollectWorldFruits']);
				if allowedSource then
					local rank = getRarityRank(child:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\49\94\209\242\23\70", "\155\99\63\163")));
					if ((rank >= minRank) and isPositionInUnlockedZone(child.Position)) then
						local hazard = isHazardNearby(child.Position, monsters);
						if not hazard then
							local dist = (child['Position'] - myPos)['Magnitude'];
							local score = (rank * 1000) - dist;
							if (isPersonal and (ownerUid == LocalPlayer['UserId'])) then
								score = score + 250;
							end
							if (score > bestScore) then
								bestScore = score;
								best = {[LUAOBFUSACTOR_DECRYPT_STR_0("\146\208\179\153", "\228\226\177\193\237\217")]=child,[LUAOBFUSACTOR_DECRYPT_STR_0("\36\162\44\235\36\164", "\134\84\208\67")]=pp,[LUAOBFUSACTOR_DECRYPT_STR_0("\3\163\149", "\60\115\204\230")]=child['Position'],[LUAOBFUSACTOR_DECRYPT_STR_0("\233\59\230\117", "\16\135\90\139")]=(child:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\114\102\19\58\90\122\121\89\113", "\24\52\20\102\83\46\52")) or child['Name']),[LUAOBFUSACTOR_DECRYPT_STR_0("\192\38\50\48", "\111\164\79\65\68")]=dist};
							end
						end
					end
				end
			end
		end
	end
	return best;
end
local function setStatus(text)
	if (text ~= Cache['LastStatusText']) then
		Cache['LastStatusText'] = text;
		local lbl = Cache['StatusLabel'] and Cache['StatusLabel']['StatusLabel'];
		if (typeof(lbl) == LUAOBFUSACTOR_DECRYPT_STR_0("\239\215\144\202\47\228\197\220", "\138\166\185\227\190\78")) then
			pcall(function()
				lbl['Text'] = text;
			end);
		end
	end
end
local function stepAutoCollectFruits(now)
	if not State['AutoCollectFruits'] then
		return;
	end
	local _, hum, root = getMyCharacter();
	if not (hum and root) then
		return;
	end
	local resetHold = Services['Workspace']:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\249\113\214\50\70\11\22\199\112\224\57\86\48\56\223", "\121\171\20\165\87\50\67")) or ((type(Mods.FruitZones) == LUAOBFUSACTOR_DECRYPT_STR_0("\210\57\187\58\188", "\98\166\88\217\86\217")) and Mods['FruitZones']['ResetHoldAttribute'] and Services['Workspace']:GetAttribute(Mods['FruitZones'].ResetHoldAttribute));
	if (resetHold and ((resetHold - Services['Workspace']:GetServerTimeNow()) > 0) and (root['Position']['X'] < CONFIG['SafeMinX'])) then
		smartMoveTo(hum, root, Vector3.new(CONFIG.SafeStopX, root['Position'].Y, math.clamp(root['Position'].Z, -40, 40)));
		setStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\196\243\109\19\131\221\226\255\119\6\198\148\204\249\119\4\198\238\243\229\124\21\207", "\188\150\150\25\97\230"));
		return;
	end
	local monsters = getMonsterStatus();
	local danger, chasingMe = isHazardNearby(root.Position, monsters);
	if (danger or chasingMe) then
		smartMoveTo(hum, root, Vector3.new(CONFIG.SafeStopX, root['Position'].Y, math.clamp(root['Position'].Z, -40, 40)));
		setStatus((chasingMe and LUAOBFUSACTOR_DECRYPT_STR_0("\254\134\91\5\5\227\221\201\124\10\13\254\211\135\88\66\33\226\212\154\75\7\30\173\151\215\31\49\13\235\223", "\141\186\233\63\98\108")) or LUAOBFUSACTOR_DECRYPT_STR_0("\208\252\35\191\33\248\228\43\246\4\230\235\39\179\101\220\229\34\165\49\244\248", "\69\145\138\76\214"));
		return;
	end
	local target = selectBestFruit(root.Position, monsters);
	if not target then
		if (root['Position']['X'] < CONFIG['SafeMinX']) then
			smartMoveTo(hum, root, Vector3.new(CONFIG.SafeStopX, root['Position'].Y, 0));
			setStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\71\206\128\157\182\24\119\143\128\135\255\37\113\201\140\201\133\25\126\202\201\193\177\25\48\217\136\133\182\18\48\201\155\156\182\2\57", "\118\16\175\233\233\223"));
		else
			setStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\184\135\52\181\224\130\115\140\196\32\181\226\132\126\128\129\49\251\244\132\115\142\151\123\245\160", "\29\235\228\85\219\142\235"));
		end
		return;
	end
	Cache['CurrentFruitTarget'] = target;
	local dist = (target['pos'] - root['Position'])['Magnitude'];
	local reach = math.max(8, target['prompt']['MaxActivationDistance'] - 1);
	if (dist <= reach) then
		if ((now - Cache['LastPromptFire']) >= 0.25) then
			Cache['LastPromptFire'] = now;
			triggerPrompt(target.prompt);
			setStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\14\192\191\220\123\71\41\85\125", "\50\93\180\218\189\23\46\71") .. tostring(target.name));
		end
	elseif ((now - Cache['LastMoveTo']) >= 0.15) then
		Cache['LastMoveTo'] = now;
		smartMoveTo(hum, root, target.pos);
		setStatus(string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\243\171\77\69\74\219\8\147\250\27\9\87\156\0\155\234\11\74\73\149", "\40\190\196\59\44\36\188"), tostring(target.name), dist));
	end
end
local function stepAutoTreadmill(now)
	if not State['AutoTreadmill'] then
		return;
	end
	local _, hum, root = getMyCharacter();
	if not (hum and root) then
		return;
	end
	local onTm = LocalPlayer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\19\75\232\166\255\124\9\49\76\208\184", "\109\92\37\188\212\154\29")) == true;
	if not onTm then
		local myPlot = getMyPlot();
		if myPlot then
			local belt = nil;
			if ((type(Mods.Speed) == LUAOBFUSACTOR_DECRYPT_STR_0("\16\238\166\207\52", "\58\100\143\196\163\81")) and (type(Mods['Speed'].GetBelt) == LUAOBFUSACTOR_DECRYPT_STR_0("\28\87\45\160\43\64\234\0", "\110\122\34\67\195\95\41\133")) and (type(Mods.TreadmillLadder) == LUAOBFUSACTOR_DECRYPT_STR_0("\97\176\89\70\211", "\182\21\209\59\42"))) then
				local lvlOk, lvl = pcall(Mods['TreadmillLadder'].GetLevel, LocalPlayer);
				local beltOk, res = pcall(Mods['Speed'].GetBelt, myPlot, (lvlOk and lvl) or 0);
				if (beltOk and (typeof(res) == LUAOBFUSACTOR_DECRYPT_STR_0("\158\89\214\9\32\176\180\82", "\222\215\55\165\125\65")) and res:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\14\208\213\31\194\192\255\94", "\42\76\177\166\122\146\161\141"))) then
					belt = res;
				end
			end
			if belt then
				if ((now - Cache['LastMoveTo']) >= 0.25) then
					Cache['LastMoveTo'] = now;
					smartMoveTo(hum, root, belt['Position'] + Vector3.new(0, 3, 0));
				end
			else
				local tm = myPlot:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\145\152\0\207\125\123\172\134\9\253\124\113\168\143\11\218", "\22\197\234\101\174\25"));
				local sign = tm and tm:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\30\61\162\210", "\230\77\84\197\188\22\207\183"));
				local part = sign and sign:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\201\21\212\232", "\85\153\116\166\156\236\193\144"));
				local pp = part and part:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\144\242\72\178\224\13\173\236\65\131\246\15\169\240\89", "\96\196\128\45\211\132"));
				if (pp and pp:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\5\159\116\71\219\162\189\204\44\189\105\80\223\191\160", "\184\85\237\27\63\178\207\212")) and pp['Enabled']) then
					local dist = (part['Position'] - root['Position'])['Magnitude'];
					if (dist <= math.max(8, pp['MaxActivationDistance'] - 1)) then
						if ((now - Cache['LastPromptFire']) >= 0.4) then
							Cache['LastPromptFire'] = now;
							triggerPrompt(pp);
						end
					elseif ((now - Cache['LastMoveTo']) >= 0.25) then
						Cache['LastMoveTo'] = now;
						smartMoveTo(hum, root, part.Position);
					end
				elseif tm then
					if ((now - Cache['LastUpgrade']) >= 1.5) then
						Cache['LastUpgrade'] = now;
						fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\61\73\14\77\9\93\12\107\26\92\8\91\5\80\5\83", "\63\104\57\105"));
					end
					local okP, piv = pcall(tm.GetPivot, tm);
					if (okP and ((now - Cache['LastMoveTo']) >= 0.25)) then
						Cache['LastMoveTo'] = now;
						smartMoveTo(hum, root, piv['Position'] + Vector3.new(0, 3, 0));
					end
				end
			end
		end
	elseif ((now - Cache['LastTapFire']) >= 0.08) then
		Cache['LastTapFire'] = now;
		fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\63\149\161\69\15\138\173\72\7\179\165\84\45\146\168\72", "\36\107\231\196"));
	end
end
if ((type(Mods.Network) == LUAOBFUSACTOR_DECRYPT_STR_0("\73\180\160\139\88", "\231\61\213\194")) and (type(Mods['Network'].OnEvent) == LUAOBFUSACTOR_DECRYPT_STR_0("\15\184\51\112\29\164\50\125", "\19\105\205\93"))) then
	pcall(function()
		table.insert(State.Connections, Mods['Network'].OnEvent(LUAOBFUSACTOR_DECRYPT_STR_0("\157\26\219\128\59\164\1\210\141\16\187\10", "\95\201\104\190\225"), function(orb)
			if (State['Unloaded'] or not State['AutoClaimOrbs']) then
				return;
			end
			if ((type(orb) == LUAOBFUSACTOR_DECRYPT_STR_0("\187\202\195\194\170", "\174\207\171\161")) and orb['Id'] and not orb['X50']) then
				task.delay(0.12, function()
					if (not State['Unloaded'] and State['AutoClaimOrbs']) then
						fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\217\236\8\242\252\218\228\242\1\220\234\213\206\242\12\250\245", "\183\141\158\109\147\152"), orb.Id);
					end
				end);
			end
		end));
	end);
end
local function stepBoosts(now)
	if (State['AutoClaimSpeedBolt'] and ((now - Cache['LastBoltFire']) >= 2.6)) then
		if ((LocalPlayer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\3\7\210\30\41\8\226\1\37\5\234", "\108\76\105\134")) ~= true) and (LocalPlayer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\216\201\190\246\227\228\193\180", "\174\139\165\209\129")) ~= true)) then
			Cache['LastBoltFire'] = now;
			fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\128\191\227\200\203\48\96\125\166\183\192\206\202\23", "\24\195\211\130\161\166\99\16"));
		end
	end
end
local function equipAnyFruitTool()
	local char, hum = getMyCharacter();
	if not (char and hum) then
		return nil;
	end
	local held = char:FindFirstChildWhichIsA(LUAOBFUSACTOR_DECRYPT_STR_0("\114\12\230\32", "\118\38\99\137\76\51"));
	if (held and held:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\219\52\16\27\29\14\252\43\0", "\64\157\70\101\114\105"))) then
		return held;
	end
	local bp = LocalPlayer:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\98\169\164\232\0\65\171\172", "\112\32\200\199\131"));
	if bp then
		for _, tool in ipairs(bp:GetChildren()) do
			if (tool:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\24\95\83\180", "\66\76\48\60\216\163\203")) and tool:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\156\148\108\250\75\224\37\183\131", "\68\218\230\25\147\63\174"))) then
				hum:EquipTool(tool);
				return tool;
			end
		end
	end
	return nil;
end
local function stepPetsAndPlot(now)
	if (State['AutoRollBaby'] or State['AutoBuyBaby']) then
		local myPlot = getMyPlot();
		if myPlot then
			local bs = myPlot:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\143\43\81\85\133\189\43\68\66", "\214\205\74\51\44"));
			if (State['AutoRollBaby'] and ((now - Cache['LastBabyRoll']) >= 0.6)) then
				local data = myPlot:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\222\77\246\253", "\23\154\44\130\156"));
				local br = data and data:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\51\167\175\183\4\22\2\179\161\186", "\115\113\198\205\206\86"));
				if (not br or (br['Value'] == "")) then
					Cache['LastBabyRoll'] = now;
					fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\166\86\252\67\166\66\234\78\139\89\206\72\129\68\237", "\58\228\55\158"));
				end
			end
			if (State['AutoBuyBaby'] and bs and ((now - Cache['LastBabyBuy']) >= 0.45)) then
				local center = bs:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\150\136\210\55\15\189\52\163\135\224\33\53\163\33", "\85\212\233\176\78\92\205")) and bs['BabySpawnPoint']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\105\93\134\246\79\74", "\130\42\56\232"));
				local anchor = center and center:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\200\160\61\211\82\48\231\165\48\194\78\60\226\186\54", "\95\138\213\68\131\32"));
				local buyPrompt = anchor and anchor:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\8\61\184", "\22\74\72\193\35"));
				if (buyPrompt and buyPrompt:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\28\107\235\64\37\116\237\76\53\73\246\87\33\105\240", "\56\76\25\132")) and buyPrompt['Enabled']) then
					Cache['LastBabyBuy'] = now;
					triggerPrompt(buyPrompt);
				end
			end
		end
	end
	if ((State['AutoFeedPets'] or State['AutoEvolvePets']) and (type(Mods.PetRenderer) == LUAOBFUSACTOR_DECRYPT_STR_0("\74\192\169\42\202", "\175\62\161\203\70")) and (type(Mods['PetRenderer'].GetAll) == LUAOBFUSACTOR_DECRYPT_STR_0("\58\200\205\16\33\53\210\205", "\85\92\189\163\115"))) then
		local ok, pets = pcall(Mods['PetRenderer'].GetAll);
		if (ok and (type(pets) == LUAOBFUSACTOR_DECRYPT_STR_0("\61\173\50\52\44", "\88\73\204\80"))) then
			for _, pet in pairs(pets) do
				if ((type(pet) == LUAOBFUSACTOR_DECRYPT_STR_0("\58\130\18\74\44", "\186\78\227\112\38\73")) and (pet['OwnerUserId'] == LocalPlayer['UserId']) and pet['PetKey']) then
					if (State['AutoEvolvePets'] and (type(Mods.Evolution) == LUAOBFUSACTOR_DECRYPT_STR_0("\232\86\255\89\86", "\26\156\55\157\53\51")) and (type(Mods['Evolution'].IsReady) == LUAOBFUSACTOR_DECRYPT_STR_0("\138\205\24\218\172\89\131\214", "\48\236\184\118\185\216"))) then
						local rOk, ready = pcall(Mods['Evolution'].IsReady, pet.PetName, pet.Evolution, pet.Xp);
						if (rOk and ready and ((now - Cache['LastEvolve']) >= 0.5)) then
							Cache['LastEvolve'] = now;
							fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\192\171\88\60\217\49\213\184\67", "\84\133\221\55\80\175"), pet.PetKey);
						end
					end
					if (State['AutoFeedPets'] and ((now - Cache['LastFeed']) >= 0.25) and (type(Mods.Evolution) == LUAOBFUSACTOR_DECRYPT_STR_0("\169\230\38\170\194", "\60\221\135\68\198\167"))) then
						local canFeedOk, canFeed = pcall(Mods['Evolution'].CanFeed, pet.Evolution);
						local readyOk, isReady = pcall(Mods['Evolution'].IsReady, pet.PetName, pet.Evolution, pet.Xp);
						if (canFeedOk and canFeed and not (readyOk and isReady)) then
							local tool = equipAnyFruitTool();
							if tool then
								Cache['LastFeed'] = now;
								fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\200\184\253\135\114\220\250", "\185\142\221\152\227\34"), pet.PetKey);
							end
						end
					end
				end
			end
		end
	end
	if ((now - Cache['LastUpgrade']) >= 1.5) then
		local didUpgrade = false;
		if State['AutoPlaceBest'] then
			fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\104\201\86\249\70\17\242\75\209", "\151\56\165\55\154\35\83"));
			didUpgrade = true;
		end
		if State['AutoUpgradeLuck'] then
			fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\140\86\6\229\149\83\2\252\161\71\0", "\142\192\35\101"));
			didUpgrade = true;
		end
		if State['AutoUpgradeTreadmill'] then
			fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\227\101\46\177\230\136\169\34\196\112\40\167\234\133\160\26", "\118\182\21\73\195\135\236\204"));
			didUpgrade = true;
		end
		if State['AutoBuyPetSlot'] then
			fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\42\41\3\112\1\25\206\4\51\14", "\157\104\92\122\32\100\109"));
			didUpgrade = true;
		end
		if State['AutoClaimOfflineCash'] then
			fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\128\170\206\195\48\8\139\173\175\175\193\207\30\38\158\163", "\203\195\198\175\170\93\71\237"));
			didUpgrade = true;
		end
		if didUpgrade then
			Cache['LastUpgrade'] = now;
		end
	end
end
local function applyWalkSpeed()
	local _, hum = getMyCharacter();
	if not hum then
		return;
	end
	if State['SpeedOverride'] then
		if not Cache['DefaultWalkSpeed'] then
			Cache['DefaultWalkSpeed'] = hum['WalkSpeed'];
		end
		local spd = State['CustomWalkSpeed'];
		if State['ClampLegitSpeed'] then
			spd = math.min(spd, getLegitMaxWalkSpeed());
		end
		hum['WalkSpeed'] = spd;
	elseif Cache['DefaultWalkSpeed'] then
		hum['WalkSpeed'] = Cache['DefaultWalkSpeed'];
		Cache['DefaultWalkSpeed'] = nil;
	end
end
local function clearSlot(slot)
	if slot['label'] then
		pcall(function()
			slot['label']:Remove();
		end);
	end
	if slot['highlight'] then
		pcall(function()
			slot['highlight']:Destroy();
		end);
	end
end
local function clearEspTable(tbl)
	for _, slot in pairs(tbl) do
		clearSlot(slot);
	end
	table.clear(tbl);
end
local function updateFruitEsp(cam, camPos)
	if not State['FruitEsp'] then
		if (next(Cache.FruitEspSlots) ~= nil) then
			clearEspTable(Cache.FruitEspSlots);
		end
		return;
	end
	local fruitsFolder = Services['Workspace']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\8\89\43\220\69\2", "\156\78\43\94\181\49\113"));
	local seen = {};
	if fruitsFolder then
		local count = 0;
		for _, child in ipairs(fruitsFolder:GetChildren()) do
			count = count + 1;
			if (count > CONFIG['MaxLoopItems']) then
				break;
			end
			if (child:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\80\233\215\166\59\66\107\102", "\25\18\136\164\195\107\35")) and (child['Name'] ~= LUAOBFUSACTOR_DECRYPT_STR_0("\216\36\170\65\123\191\226\180\231\57\161", "\216\136\77\201\47\18\220\161"))) then
				local rar = child:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\31\237\57\211\28\197", "\226\77\140\75\186\104\188"));
				if (getRarityRank(rar) >= State['EspMinRarityIdx']) then
					seen[child] = true;
					local slot = Cache['FruitEspSlots'][child];
					if not slot then
						slot = {[LUAOBFUSACTOR_DECRYPT_STR_0("\181\207\210\58\67", "\47\217\174\176\95")]=makeDrawing(LUAOBFUSACTOR_DECRYPT_STR_0("\140\216\110\22", "\70\216\189\22\98\210\52\24")),[LUAOBFUSACTOR_DECRYPT_STR_0("\210\214\164\143\223\211\216\171\147", "\179\186\191\195\231")]=Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\209\54\31\236\245\54\31\236\237", "\132\153\95\120"))};
						slot['highlight']['DepthMode'] = Enum['HighlightDepthMode']['AlwaysOnTop'];
						slot['highlight']['FillTransparency'] = 0.55;
						slot['highlight']['OutlineColor'] = Color3.fromRGB(255, 225, 80);
						slot['highlight']['FillColor'] = Color3.fromRGB(255, 175, 45);
						slot['highlight']['Adornee'] = child;
						slot['highlight']['Parent'] = HighlightFolder;
						if slot['label'] then
							slot['label']['Size'] = 13;
							slot['label']['Center'] = true;
							slot['label']['Outline'] = true;
							slot['label']['Color'] = Color3.fromRGB(255, 225, 95);
						end
						Cache['FruitEspSlots'][child] = slot;
					end
					if (cam and slot['label']) then
						local pos, onScreen = cam:WorldToViewportPoint(child['Position'] + Vector3.new(0, 1.5, 0));
						if (onScreen and (pos['Z'] > 0)) then
							local dist = math.floor((child['Position'] - camPos)['Magnitude'] + 0.5);
							local fn = child:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\151\160\27\36\227\244\161\188\183", "\192\209\210\110\77\151\186")) or child['Name'];
							slot['label']['Text'] = string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\219\70\49\212\191\129\243\67\106\172\251\201\169", "\164\128\99\66\137\159"), tostring(rar or LUAOBFUSACTOR_DECRYPT_STR_0("\35\134\228\179\15\135", "\222\96\233\137")), tostring(fn), dist);
							slot['label']['Position'] = Vector2.new(pos.X, pos.Y);
							slot['label']['Visible'] = true;
						else
							slot['label']['Visible'] = false;
						end
					end
				end
			end
		end
	end
	for obj, slot in pairs(Cache.FruitEspSlots) do
		if not seen[obj] then
			clearSlot(slot);
			Cache['FruitEspSlots'][obj] = nil;
		end
	end
end
local function updateMonsterEsp(cam, camPos)
	if not State['MonsterEsp'] then
		if (next(Cache.MonsterEspSlots) ~= nil) then
			clearEspTable(Cache.MonsterEspSlots);
		end
		return;
	end
	local monsters = getMonsterStatus();
	local seen = {};
	for _, m in ipairs(monsters) do
		seen[m['model']] = true;
		local slot = Cache['MonsterEspSlots'][m['model']];
		if not slot then
			slot = {[LUAOBFUSACTOR_DECRYPT_STR_0("\181\178\165\26\132", "\144\217\211\199\127\232\147")]=makeDrawing(LUAOBFUSACTOR_DECRYPT_STR_0("\204\42\38\60", "\36\152\79\94\72\181\37\98")),[LUAOBFUSACTOR_DECRYPT_STR_0("\223\209\64\55\219\209\64\55\195", "\95\183\184\39")]=Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\157\54\224\46\88\137\5\189\43", "\98\213\95\135\70\52\224"))};
			slot['highlight']['DepthMode'] = Enum['HighlightDepthMode']['AlwaysOnTop'];
			slot['highlight']['FillTransparency'] = 0.65;
			slot['highlight']['Adornee'] = m['model'];
			slot['highlight']['Parent'] = HighlightFolder;
			if slot['label'] then
				slot['label']['Size'] = 13;
				slot['label']['Center'] = true;
				slot['label']['Outline'] = true;
			end
			Cache['MonsterEspSlots'][m['model']] = slot;
		end
		local col = (m['sleeping'] and Color3.fromRGB(115, 220, 130)) or Color3.fromRGB(255, 65, 65);
		slot['highlight']['FillColor'] = col;
		slot['highlight']['OutlineColor'] = col;
		if (cam and slot['label']) then
			local pos, onScreen = cam:WorldToViewportPoint(m['pos'] + Vector3.new(0, 5, 0));
			if (onScreen and (pos['Z'] > 0)) then
				local dist = math.floor((m['pos'] - camPos)['Magnitude'] + 0.5);
				slot['label']['Color'] = col;
				slot['label']['Text'] = string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\187\176\137\76\17\237\158\137\50\80\243", "\52\158\195\169\23"), tostring(m.name), (m['sleeping'] and LUAOBFUSACTOR_DECRYPT_STR_0("\73\144\23\81\182", "\235\26\220\82\20\230\85\27")) or LUAOBFUSACTOR_DECRYPT_STR_0("\169\150\200\233\81", "\20\232\193\137\162"), dist);
				slot['label']['Position'] = Vector2.new(pos.X, pos.Y);
				slot['label']['Visible'] = true;
			else
				slot['label']['Visible'] = false;
			end
		end
	end
	for obj, slot in pairs(Cache.MonsterEspSlots) do
		if not seen[obj] then
			clearSlot(slot);
			Cache['MonsterEspSlots'][obj] = nil;
		end
	end
end
local function updatePlayerEsp(cam, camPos)
	if not State['PlayerEsp'] then
		if (next(Cache.PlayerEspSlots) ~= nil) then
			clearEspTable(Cache.PlayerEspSlots);
		end
		return;
	end
	local seen = {};
	for _, plr in ipairs(Services['Players']:GetPlayers()) do
		if ((plr ~= LocalPlayer) and plr['Character']) then
			local root = plr['Character']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\10\202\200\167\233\131\30\117\16\208\202\178\215\141\5\101", "\17\66\191\165\198\135\236\119"));
			if root then
				seen[plr] = true;
				local slot = Cache['PlayerEspSlots'][plr];
				if not slot then
					slot = {[LUAOBFUSACTOR_DECRYPT_STR_0("\3\174\172\22\243", "\177\111\207\206\115\159\136\140")]=makeDrawing(LUAOBFUSACTOR_DECRYPT_STR_0("\49\140\8\0", "\63\101\233\112\116\180\47")),[LUAOBFUSACTOR_DECRYPT_STR_0("\203\50\234\26\244\63\196\51\249", "\86\163\91\141\114\152")]=Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\123\2\115\123\54\90\12\124\103", "\90\51\107\20\19"))};
					slot['highlight']['DepthMode'] = Enum['HighlightDepthMode']['AlwaysOnTop'];
					slot['highlight']['FillTransparency'] = 0.7;
					slot['highlight']['FillColor'] = Color3.fromRGB(95, 195, 255);
					slot['highlight']['OutlineColor'] = Color3.fromRGB(255, 255, 255);
					slot['highlight']['Adornee'] = plr['Character'];
					slot['highlight']['Parent'] = HighlightFolder;
					if slot['label'] then
						slot['label']['Size'] = 13;
						slot['label']['Center'] = true;
						slot['label']['Outline'] = true;
						slot['label']['Color'] = Color3.fromRGB(160, 220, 255);
					end
					Cache['PlayerEspSlots'][plr] = slot;
				end
				if (cam and slot['label']) then
					local pos, onScreen = cam:WorldToViewportPoint(root['Position'] + Vector3.new(0, 3.5, 0));
					if (onScreen and (pos['Z'] > 0)) then
						local dist = math.floor((root['Position'] - camPos)['Magnitude'] + 0.5);
						slot['label']['Text'] = string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\200\227\197\167\120\137\253\204", "\93\237\144\229\143"), plr['DisplayName'] or plr['Name'], dist);
						slot['label']['Position'] = Vector2.new(pos.X, pos.Y);
						slot['label']['Visible'] = true;
					else
						slot['label']['Visible'] = false;
					end
				end
			end
		end
	end
	for obj, slot in pairs(Cache.PlayerEspSlots) do
		if not seen[obj] then
			clearSlot(slot);
			Cache['PlayerEspSlots'][obj] = nil;
		end
	end
end
local function safeLobbyTeleport(targetName)
	local char, _, root = getMyCharacter();
	if not (char and root) then
		return;
	end
	local destPos = nil;
	if (targetName == LUAOBFUSACTOR_DECRYPT_STR_0("\56\239\176\41\7\73\1", "\38\117\150\144\121\107")) then
		local plot = getMyPlot();
		local bp = plot and plot:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\15\186\253\63\61\183\239\46\40", "\90\77\219\142"));
		if bp then
			destPos = bp['Position'] + Vector3.new(0, 4, 0);
		end
	elseif (targetName == LUAOBFUSACTOR_DECRYPT_STR_0("\213\1\45\53\12\37\117\233\16\41", "\26\134\100\65\89\44\103")) then
		local b = Services['Workspace']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\211\236\63\55\172\226", "\196\145\131\80\67")) and Services['Workspace']['Booths']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\45\181\10\4", "\136\126\208\102\104\120"));
		if b then
			destPos = b:GetPivot()['Position'] + Vector3.new(0, 3, 5);
		end
	elseif (targetName == LUAOBFUSACTOR_DECRYPT_STR_0("\76\152\207\74\163\65\125\115\119\133\218\75", "\49\24\234\174\35\207\50\93")) then
		local b = Services['Workspace']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\46\253\242\156\121\31", "\17\108\146\157\232")) and Services['Workspace']['Booths']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\127\209\21\228\35\187", "\200\43\163\116\141\79"));
		if b then
			destPos = b:GetPivot()['Position'] + Vector3.new(0, 3, 5);
		end
	elseif (targetName == LUAOBFUSACTOR_DECRYPT_STR_0("\153\35\46\138\191\250\163\146\55\62\139\185\250\230", "\131\223\86\93\227\208\148")) then
		local f = Services['Workspace']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\197\80\184\181\9\188\236\75\183\186\14", "\213\131\37\214\214\125")) and Services['Workspace']['Functionals']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\0\62\54\182\238\40", "\129\70\75\69\223"));
		if f then
			destPos = f:GetPivot()['Position'] + Vector3.new(0, 3, 5);
		end
	elseif (targetName == LUAOBFUSACTOR_DECRYPT_STR_0("\117\202\245\236\60\202\72\223\225\232\114\236\67", "\143\38\171\147\137\28")) then
		destPos = Vector3.new(CONFIG.SafeStopX, CONFIG['GroundY'] + 3, 0);
	end
	if (destPos and (destPos['X'] >= CONFIG['SafeMinX'])) then
		root['AssemblyLinearVelocity'] = Vector3.new();
		char:PivotTo(CFrame.new(destPos));
	end
end
local window = HubUI.CreateHub({[LUAOBFUSACTOR_DECRYPT_STR_0("\247\131\180\246\45\226\217\213", "\180\176\226\217\147\99\131")]=LUAOBFUSACTOR_DECRYPT_STR_0("\246\175\32\11\197\188\111\38\147\137\42\19", "\103\179\217\79"),[LUAOBFUSACTOR_DECRYPT_STR_0("\109\182\17\208\114\132\172\88\163", "\195\42\215\124\181\33\236")]=LUAOBFUSACTOR_DECRYPT_STR_0("\40\79\56\50\51\253\77\120\119\14\32\236", "\152\109\57\87\94\69"),[LUAOBFUSACTOR_DECRYPT_STR_0("\207\210\24\176\183\221\90", "\200\153\183\106\195\222\178\52")]=LUAOBFUSACTOR_DECRYPT_STR_0("\99\173\216", "\58\82\131\232\93\41"),[LUAOBFUSACTOR_DECRYPT_STR_0("\183\88\215\18\81\58\168\82\201", "\95\227\55\176\117\61")]=Enum['KeyCode']['RightShift'],[LUAOBFUSACTOR_DECRYPT_STR_0("\63\107\42\101\170\21\123", "\203\120\30\67\43")]=LUAOBFUSACTOR_DECRYPT_STR_0("\210\44\72\226\215\232\13\88\237\254\228\44", "\185\145\69\45\143")});
if not window then
	pcall(function()
		HighlightFolder:Destroy();
	end);
	return;
end
local tabFarm = window:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\172\30\11\171", "\188\234\127\121\198"), "F");
local cardFruits = window:CreateModuleCard(tabFarm, {[LUAOBFUSACTOR_DECRYPT_STR_0("\22\51\30\134", "\227\88\82\115")]=LUAOBFUSACTOR_DECRYPT_STR_0("\98\10\174\168\66\80\76\19\182\162\1\103\3\57\168\178\11\103\80", "\19\35\127\218\199\98"),[LUAOBFUSACTOR_DECRYPT_STR_0("\56\254\25\225", "\130\124\155\106")]=LUAOBFUSACTOR_DECRYPT_STR_0("\249\206\241\166\183\182\108\190\193\195\255\161\164\182\117\177\149\222\248\163\172\245\119\186\209\139\236\160\173\243\111\255\147\139\251\160\173\229\104\186\199\139\242\160\167\241\121", "\223\181\171\150\207\195\150\28"),[LUAOBFUSACTOR_DECRYPT_STR_0("\100\59\240\157\30\69\46\224\166", "\105\44\90\131\206")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\215\225\161\138\28\63\235\245\161", "\94\159\128\210\217\104")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\121\247\15\171\86\126\245\73\68\248\18\170\76", "\26\48\153\102\223\63\31\153")]=LUAOBFUSACTOR_DECRYPT_STR_0("\43\68\225\246", "\147\98\32\141"),[LUAOBFUSACTOR_DECRYPT_STR_0("\49\77\234\222\15\87\71\55\77", "\43\120\35\131\170\102\54")]=State['AutoCollectFruits'],[LUAOBFUSACTOR_DECRYPT_STR_0("\113\30\151\183\171\180\129\80", "\228\52\102\231\214\197\208")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\49\238\86\194\235\133\30\211\26", "\182\126\128\21\170\138\235\121")]=function(v)
	State['AutoCollectFruits'] = v;
	if not v then
		setStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\162\222\57\227", "\102\235\186\85\134\230\115\80"));
	end
end});
Cache['StatusLabel'] = cardFruits;
cardFruits:AddDropdownRow(LUAOBFUSACTOR_DECRYPT_STR_0("\122\5\48\31\84\198\55\94\24\126\109\115\198\43\67\21", "\66\55\108\94\63\18\180"), CONFIG.RarityNames, State.MinFruitRarityIdx, function(idx)
	State['MinFruitRarityIdx'] = idx or 1;
end);
cardFruits:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\39\153\128\54\43\25\35\130\151\59\35\25\50\159\144\62\51\74", "\57\116\237\229\87\71"), State.CollectWorldFruits, function(v)
	State['CollectWorldFruits'] = v;
end);
cardFruits:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\154\180\255\244\120\224\70\166\241\203\245\98\231\83\185", "\39\202\209\141\135\23\142"), State.CollectPersonalFruits, function(v)
	State['CollectPersonalFruits'] = v;
end);
cardFruits:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\222\37\6\3\54\184\222\36\8\1\55\184\210\60\7\25\38\253\237\32", "\152\159\83\105\106\82"), State.AvoidAwakeMonsters, function(v)
	State['AvoidAwakeMonsters'] = v;
end);
local cardTreadmill = window:CreateModuleCard(tabFarm, {[LUAOBFUSACTOR_DECRYPT_STR_0("\175\199\92\247", "\60\225\166\49\146\169")]=LUAOBFUSACTOR_DECRYPT_STR_0("\27\12\42\43\5\10\38\18\35\106\71\71\28\14\42\47\5", "\103\79\126\79\74\97"),[LUAOBFUSACTOR_DECRYPT_STR_0("\158\122\192\112", "\122\218\31\179\19\62")]=LUAOBFUSACTOR_DECRYPT_STR_0("\146\195\217\206\137\149\87\182\215\201\204\192\173\73\255\150\239\206\198\178\81\243\249\223\195\218\225\3\243\229\221\196\204\165\103\188\218\217\210", "\37\211\182\173\161\169\193"),[LUAOBFUSACTOR_DECRYPT_STR_0("\223\59\94\234\63\114\173\244\50", "\217\151\90\45\185\72\27")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\230\100\247\19\88\199\121\227", "\54\163\28\135\114")]=true});
cardTreadmill:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\9\206\73\141\14\75\58\222\92\134\67\118\36\215", "\31\72\187\61\226\46"), State.AutoTreadmill, function(v)
	State['AutoTreadmill'] = v;
end);
cardTreadmill:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\226\19\87\221\7\93\40\194\15\78\146\101\113\43\208\18\3\253\85\124\55\131\78\101\192\66\123\109", "\68\163\102\35\178\39\30"), State.AutoClaimOrbs, function(v)
	State['AutoClaimOrbs'] = v;
end);
cardTreadmill:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\159\101\206\200\67\150\143\16\183\125\154\244\19\176\134\21\156\127\214\211", "\113\222\16\186\167\99\213\227"), State.AutoClaimSpeedBolt, function(v)
	State['AutoClaimSpeedBolt'] = v;
end);
local tabPets = window:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\30\11\239\229", "\150\78\110\155"), "P");
local cardPetCare = window:CreateModuleCard(tabPets, {[LUAOBFUSACTOR_DECRYPT_STR_0("\171\196\42\228", "\32\229\165\71\129\196\126\223")]=LUAOBFUSACTOR_DECRYPT_STR_0("\229\140\193\133\205\149\230\159\203\141\151\208\131\207\132\163\128\215\202\140\215", "\181\163\233\164\225\225"),[LUAOBFUSACTOR_DECRYPT_STR_0("\116\142\45\116", "\23\48\235\94")]=LUAOBFUSACTOR_DECRYPT_STR_0("\93\207\204\82\23\21\215\121\222\148\29\114\37\221\112\204\221\17\23\1\221\112\214\152\27\23\17\199\101", "\178\28\186\184\61\55\83"),[LUAOBFUSACTOR_DECRYPT_STR_0("\236\204\84\15\229\7\225\199\197", "\149\164\173\39\92\146\110")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\214\63\0\30\20\31\246\35", "\123\147\71\112\127\122")]=true});
cardPetCare:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\237\216\150\126\6\234\200\135\117\6\228\200\142\117\9\238\204\133\49\96\222\216\139\101\85", "\38\172\173\226\17"), State.AutoFeedPets, function(v)
	State['AutoFeedPets'] = v;
end);
cardPetCare:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\108\4\56\224\13\52\58\224\65\7\41\175\127\20\45\235\84\81\28\234\89\2", "\143\45\113\76"), State.AutoEvolvePets, function(v)
	State['AutoEvolvePets'] = v;
end);
cardPetCare:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\153\173\8\51\248\138\19\48\180\248\62\61\186\161", "\92\216\216\124"), State.AutoRollBaby, function(v)
	State['AutoRollBaby'] = v;
end);
cardPetCare:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\122\39\184\79\189\121\39\181\0\223\90\48\181", "\157\59\82\204\32"), State.AutoBuyBaby, function(v)
	State['AutoBuyBaby'] = v;
end);
local cardUpgrades = window:CreateModuleCard(tabPets, {[LUAOBFUSACTOR_DECRYPT_STR_0("\22\63\238\255", "\209\88\94\131\154\137\138\179")]=LUAOBFUSACTOR_DECRYPT_STR_0("\24\173\203\104\94\101\113\23\56\166\214\125\26\38\34", "\66\72\193\164\28\126\67\81"),[LUAOBFUSACTOR_DECRYPT_STR_0("\195\41\187\91", "\22\135\76\200\56\70")]=LUAOBFUSACTOR_DECRYPT_STR_0("\172\37\236\43\29\195\152\41\184\23\81\238\153\35\180\100\113\244\142\59\184\98\29\213\159\53\249\32\80\232\129\60", "\129\237\80\152\68\61"),[LUAOBFUSACTOR_DECRYPT_STR_0("\121\169\23\192\11\30\76\82\160", "\56\49\200\100\147\124\119")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\233\38\175\241\194\58\186\244", "\144\172\94\223")]=true});
cardUpgrades:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\5\26\182\72\100\63\174\70\39\10\226\101\33\28\182\7\20\10\182\84", "\39\68\111\194"), State.AutoPlaceBest, function(v)
	State['AutoPlaceBest'] = v;
end);
cardUpgrades:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\247\179\243\200\57\130\198\161\245\198\125\178\150\138\242\196\114", "\215\182\198\135\167\25"), State.AutoUpgradeLuck, function(v)
	State['AutoUpgradeLuck'] = v;
end);
cardUpgrades:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\172\92\254\71\205\124\250\79\159\72\238\77\205\125\248\77\140\77\231\65\129\69", "\40\237\41\138"), State.AutoUpgradeTreadmill, function(v)
	State['AutoUpgradeTreadmill'] = v;
end);
cardUpgrades:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\230\97\238\247\10\229\97\227\184\122\194\96\186\203\70\200\96", "\42\167\20\154\152"), State.AutoBuyPetSlot, function(v)
	State['AutoBuyPetSlot'] = v;
end);
cardUpgrades:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\107\235\182\77\49\2\70\255\171\79\49\14\76\248\174\75\127\36\10\221\163\81\121", "\65\42\158\194\34\17"), State.AutoClaimOfflineCash, function(v)
	State['AutoClaimOfflineCash'] = v;
end);
local tabVis = window:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\44\46\65\25\44\225\8", "\142\122\71\50\108\77\141\123"), "V");
local cardEsp = window:CreateModuleCard(tabVis, {[LUAOBFUSACTOR_DECRYPT_STR_0("\59\163\242\29", "\91\117\194\159\120")]=LUAOBFUSACTOR_DECRYPT_STR_0("\63\46\14\88\26\231\33\8\17\63\1\38", "\68\122\125\94\120\85\145"),[LUAOBFUSACTOR_DECRYPT_STR_0("\51\25\220\93", "\218\119\124\175\62\168\185")]=LUAOBFUSACTOR_DECRYPT_STR_0("\131\226\93\205\177\227\4\132\132\231\73\207\160\176\101\203\171\227\92\193\183\227\8\130\229\192\68\197\188\245\90\215", "\164\197\144\40"),[LUAOBFUSACTOR_DECRYPT_STR_0("\171\241\185\184\202\191\151\243\162", "\214\227\144\202\235\189")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\200\189\151\122\30\183\86\56", "\92\141\197\231\27\112\211\51")]=true});
cardEsp:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\192\237\159\170\197\166\218\185\147", "\177\134\159\234\195"), State.FruitEsp, function(v)
	State['FruitEsp'] = v;
end);
cardEsp:AddDropdownRow(LUAOBFUSACTOR_DECRYPT_STR_0("\152\216\15\224\228\180\229\127\146\200\175\226\43\185", "\169\221\139\95\192"), CONFIG.RarityNames, State.EspMinRarityIdx, function(idx)
	State['EspMinRarityIdx'] = idx or 1;
end);
cardEsp:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\243\132\113\44\54\35\204\203\90\12\18\102\150\184\115\58\39\54\145\170\104\62\41\35\151", "\70\190\235\31\95\66"), State.MonsterEsp, function(v)
	State['MonsterEsp'] = v;
end);
cardEsp:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\138\238\27\255\224\168\162\63\213\213", "\133\218\130\122\134"), State.PlayerEsp, function(v)
	State['PlayerEsp'] = v;
end);
local tabMove = window:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\17\240\245\193", "\88\92\159\131\164\188\195"), "M");
local cardMove = window:CreateModuleCard(tabMove, {[LUAOBFUSACTOR_DECRYPT_STR_0("\174\47\178\78", "\189\224\78\223\43\183\139")]=LUAOBFUSACTOR_DECRYPT_STR_0("\29\253\140\19\129\2\243\137\25\204\33\232\131\25\207\110\186\202\34\196\34\249\154\25\211\58\239", "\161\78\156\234\118"),[LUAOBFUSACTOR_DECRYPT_STR_0("\131\178\218\223", "\188\199\215\169")]=LUAOBFUSACTOR_DECRYPT_STR_0("\206\12\76\107\237\255\29\76\59\201\242\29\86\93\228\245\7\88\59\174\188\26\90\105\254\249\27\31\104\248\249\12\91\59\235\253\25", "\136\156\105\63\27"),[LUAOBFUSACTOR_DECRYPT_STR_0("\51\141\106\7\12\133\109\55\19", "\84\123\236\25")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\213\147\186\22\162\177\245\143", "\213\144\235\202\119\204")]=true});
cardMove:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\20\25\210\33\27\51\72\38\28\158\5\62\38\95\49\17\218\47", "\45\67\120\190\74\72\67"), State.SpeedOverride, function(v)
	State['SpeedOverride'] = v;
end);
cardMove:AddStepperRow(LUAOBFUSACTOR_DECRYPT_STR_0("\23\35\225\174\202\152\235\236\36", "\137\64\66\141\197\153\232\142"), 16, 150, State.CustomWalkSpeed, function(v)
	State['CustomWalkSpeed'] = v;
end);
cardMove:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\32\220\35\171\152\67\196\45\230\164\6\215\43\178\200\46\209\58\230\187\19\213\39\162", "\232\99\176\66\198"), State.ClampLegitSpeed, function(v)
	State['ClampLegitSpeed'] = v;
end);
cardMove:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\197\47\46\15\117\132\237\41\172\11\61\11\107", "\76\140\65\72\102\27\237\153"), State.InfiniteJump, function(v)
	State['InfiniteJump'] = v;
end);
cardMove:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\126\223\26\215\199\14\172\94\128\86\255\206\65\142\70\213\2", "\222\42\186\118\178\183\97"), LUAOBFUSACTOR_DECRYPT_STR_0("\122\227", "\234\61\140\36"), function()
	safeLobbyTeleport(LUAOBFUSACTOR_DECRYPT_STR_0("\12\196\250\66\3\46\201", "\111\65\189\218\18"));
end);
cardMove:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\119\78\23\48\27\83\189\87\17\91\6\10\90\170\3\110\21\33\25\93\161\64\78", "\207\35\43\123\85\107\60"), LUAOBFUSACTOR_DECRYPT_STR_0("\87\165", "\25\16\202\192\138"), function()
	safeLobbyTeleport(LUAOBFUSACTOR_DECRYPT_STR_0("\206\202\171\231\233\209\243\223\191\227\167\247\248", "\148\157\171\205\130\201"));
end);
cardMove:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\23\209\120\44\193\249\49\192\46\105\226\243\47\216\52\11\222\249\55\220", "\150\67\180\20\73\177"), LUAOBFUSACTOR_DECRYPT_STR_0("\170\23", "\45\237\120\122"), function()
	safeLobbyTeleport(LUAOBFUSACTOR_DECRYPT_STR_0("\228\237\174\32\151\202\173\35\195\224", "\76\183\136\194"));
end);
cardMove:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\78\227\233\61\64\64\6\110\188\165\30\69\92\29\117\232\165\21\81\76\28\115\232\224", "\116\26\134\133\88\48\47"), LUAOBFUSACTOR_DECRYPT_STR_0("\57\206", "\18\126\161\192\132\221"), function()
	safeLobbyTeleport(LUAOBFUSACTOR_DECRYPT_STR_0("\121\61\189\13\89\81\104\131\5\85\87\33\160\1", "\54\63\72\206\100"));
end);
cardMove:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\224\80\65\127\165\84\220\81\64\104\165\75\205\77\86\58\173\93\248\106\12", "\27\168\57\37\26\133"), State.HideOtherPets, function(v)
	State['HideOtherPets'] = v;
	fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\24\186\120\169\195\40\153\121\188\195\36\164\123", "\183\77\202\28\200"), LUAOBFUSACTOR_DECRYPT_STR_0("\33\58\140\31\56\39\129\13\5\3\140\28\4", "\104\119\83\233"), not v);
end);
cardMove:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\212\246\51\43\14\212\222\12", "\35\149\152\71\66"), State.AntiAfk, function(v)
	State['AntiAfk'] = v;
end);
table.insert(State.Connections, Services['RunService']['RenderStepped']:Connect(function()
	if State['Unloaded'] then
		return;
	end
	local cam = Services['Workspace']['CurrentCamera'];
	local camPos = (cam and cam['CFrame']['Position']) or Vector3.new();
	updateFruitEsp(cam, camPos);
	updateMonsterEsp(cam, camPos);
	updatePlayerEsp(cam, camPos);
end));
table.insert(State.Connections, Services['RunService']['Heartbeat']:Connect(function()
	if State['Unloaded'] then
		return;
	end
	local now = os.clock();
	applyWalkSpeed();
	stepAutoCollectFruits(now);
	stepAutoTreadmill(now);
	stepBoosts(now);
	stepPetsAndPlot(now);
end));
table.insert(State.Connections, Services['UserInputService']['JumpRequest']:Connect(function()
	if (State['Unloaded'] or not State['InfiniteJump']) then
		return;
	end
	local _, hum = getMyCharacter();
	if hum then
		hum:ChangeState(Enum['HumanoidStateType'].Jumping);
	end
end));
table.insert(State.Connections, LocalPlayer['Idled']:Connect(function()
	if (State['Unloaded'] or not State['AntiAfk']) then
		return;
	end
	if Services['VirtualUser'] then
		pcall(function()
			Services['VirtualUser']:CaptureController();
			Services['VirtualUser']:ClickButton2(Vector2.new());
		end);
	end
end));
local function unloadAll()
	if State['Unloaded'] then
		return;
	end
	State['Unloaded'] = true;
	State['SpeedOverride'] = false;
	State['FruitEsp'] = false;
	State['MonsterEsp'] = false;
	State['PlayerEsp'] = false;
	for _, conn in ipairs(State.Connections) do
		pcall(function()
			conn:Disconnect();
		end);
	end
	table.clear(State.Connections);
	clearEspTable(Cache.FruitEspSlots);
	clearEspTable(Cache.MonsterEspSlots);
	clearEspTable(Cache.PlayerEspSlots);
	pcall(function()
		HighlightFolder:Destroy();
	end);
	if Cache['DefaultWalkSpeed'] then
		local _, hum = getMyCharacter();
		if hum then
			hum['WalkSpeed'] = Cache['DefaultWalkSpeed'];
		end
		Cache['DefaultWalkSpeed'] = nil;
	end
	if (env['__CiemnyEvolveAPetUnload'] == unloadAll) then
		env['__CiemnyEvolveAPetUnload'] = nil;
	end
end
env['__CiemnyEvolveAPetUnload'] = unloadAll;
window:OnUnload(unloadAll);
