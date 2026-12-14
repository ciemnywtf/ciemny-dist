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
local function getMySpeedValue()
	if ((type(Mods.Speed) == LUAOBFUSACTOR_DECRYPT_STR_0("\82\77\195\175\243", "\168\38\44\161\195\150")) and (type(Mods['Speed'].GetSpeed) == LUAOBFUSACTOR_DECRYPT_STR_0("\134\233\140\117\36\225\185\24", "\118\224\156\226\22\80\136\214"))) then
		local ok, s = pcall(Mods['Speed'].GetSpeed, LocalPlayer);
		if (ok and (type(s) == LUAOBFUSACTOR_DECRYPT_STR_0("\76\251\84\130\71\252", "\224\34\142\57"))) then
			return s;
		end
	end
	local ls = LocalPlayer:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\210\162\196\217\118\227\78\26\223\179\214", "\110\190\199\165\189\19\145\61"));
	local spd = ls and ls:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\233\251\114\237\143", "\167\186\139\23\136\235"));
	if (spd and spd:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\52\160\133\15\31\167\190\12\22\160\141", "\109\122\213\232"))) then
		return spd['Value'];
	end
	return 0;
end
local function getLegitMaxWalkSpeed()
	if ((type(Mods.Speed) == LUAOBFUSACTOR_DECRYPT_STR_0("\250\246\160\60\235", "\80\142\151\194")) and (type(Mods['Speed'].ToWalkSpeed) == LUAOBFUSACTOR_DECRYPT_STR_0("\5\211\121\79\23\207\120\66", "\44\99\166\23"))) then
		local ok, ws = pcall(Mods['Speed'].ToWalkSpeed, getMySpeedValue());
		if (ok and (type(ws) == LUAOBFUSACTOR_DECRYPT_STR_0("\114\226\36\52\54\182", "\196\28\151\73\86\83"))) then
			return math.max(16, ws * 1.15);
		end
	end
	return 32;
end
local function getMaxUnlockedZoneX()
	local mySpeed = getMySpeedValue();
	local minAllowedX = CONFIG['SafeMinX'] - 100;
	if ((type(Mods.FruitZones) == LUAOBFUSACTOR_DECRYPT_STR_0("\231\2\43\28\135", "\22\147\99\73\112\226\56\120")) and (type(Mods['FruitZones'].Zones) == LUAOBFUSACTOR_DECRYPT_STR_0("\172\116\224\249\136", "\237\216\21\130\149"))) then
		minAllowedX = CONFIG['SafeMinX'];
		for _, zone in ipairs(Mods['FruitZones'].Zones) do
			if ((type(zone) == LUAOBFUSACTOR_DECRYPT_STR_0("\150\79\93\83\181", "\62\226\46\63\63\208\169")) and (type(zone.RequiredSpeed) == LUAOBFUSACTOR_DECRYPT_STR_0("\235\12\88\129\26\31", "\62\133\121\53\227\127\109\79")) and (mySpeed >= zone['RequiredSpeed'])) then
				if ((type(zone.MinX) == LUAOBFUSACTOR_DECRYPT_STR_0("\30\1\63\247\211\188", "\194\112\116\82\149\182\206")) and (zone['MinX'] < minAllowedX)) then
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
	local sd = Services['ReplicatedStorage']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\10\173\94\14\197\240\42\56\188\77", "\110\89\200\44\120\160\130"));
	local mFolder = sd and sd:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\134\204\69\85\87\79\41\94", "\45\203\163\43\38\35\42\91"));
	if mFolder then
		for _, cfg in ipairs(mFolder:GetChildren()) do
			local sleep = cfg:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\225\137\217\38\151\160\90\213", "\52\178\229\188\67\231\201")) == true;
			local chaseUid = cfg:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\2\73\81\23\242\105\48\36\83\121\0", "\67\65\33\48\100\151\60"));
			local home = cfg:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\247\232\163\221", "\147\191\135\206\184"));
			monstersData[cfg['Name']] = {[LUAOBFUSACTOR_DECRYPT_STR_0("\138\41\171\196", "\210\228\72\198\161\184\51")]=cfg['Name'],[LUAOBFUSACTOR_DECRYPT_STR_0("\37\69\246\21\99\199\56\78", "\174\86\41\147\112\19")]=sleep,[LUAOBFUSACTOR_DECRYPT_STR_0("\88\8\140\24\44\1\22\134\94", "\203\59\96\237\107\69\111\113")]=(chaseUid == LocalPlayer['UserId']),[LUAOBFUSACTOR_DECRYPT_STR_0("\44\25\161\228", "\183\68\118\204\129\81\144")]=(((typeof(home) == LUAOBFUSACTOR_DECRYPT_STR_0("\56\168\115\240\4\144\93", "\226\110\205\16\132\107")) and home) or nil)};
		end
	end
	local visuals = {};
	local mv = Services['Workspace']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\198\204\238\202\85\238\209\214\208\82\254\194\236\202", "\33\139\163\128\185"));
	if mv then
		for _, mdl in ipairs(mv:GetChildren()) do
			if mdl:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\122\87\0\219\91", "\190\55\56\100")) then
				local ok, piv = pcall(mdl.GetPivot, mdl);
				if ok then
					table.insert(visuals, {[LUAOBFUSACTOR_DECRYPT_STR_0("\91\160\56\27\31", "\147\54\207\92\126\115\131")]=mdl,[LUAOBFUSACTOR_DECRYPT_STR_0("\29\62\38", "\30\109\81\85\29\109")]=piv['Position']});
				end
			end
		end
	end
	local list = {};
	for _, v in ipairs(visuals) do
		local matchedZone = nil;
		local bestDist = math['huge'];
		if ((type(Mods.FruitZones) == LUAOBFUSACTOR_DECRYPT_STR_0("\235\112\86\186\51", "\156\159\17\52\214\86\190")) and (type(Mods['FruitZones'].Zones) == LUAOBFUSACTOR_DECRYPT_STR_0("\186\238\191\176\171", "\220\206\143\221"))) then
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
		table.insert(list, {[LUAOBFUSACTOR_DECRYPT_STR_0("\139\114\41\18\212", "\178\230\29\77\119\184\172")]=v['model'],[LUAOBFUSACTOR_DECRYPT_STR_0("\229\177\25", "\152\149\222\106\123\23")]=v['pos'],[LUAOBFUSACTOR_DECRYPT_STR_0("\211\39\251\70", "\213\189\70\150\35")]=((matchedZone and matchedZone['name']) or LUAOBFUSACTOR_DECRYPT_STR_0("\98\90\122\27\91\80\102", "\104\47\53\20")),[LUAOBFUSACTOR_DECRYPT_STR_0("\176\64\132\25\172\6\173\75", "\111\195\44\225\124\220")]=((matchedZone and matchedZone['sleeping']) or false),[LUAOBFUSACTOR_DECRYPT_STR_0("\219\78\1\96\162\165\223\107\5", "\203\184\38\96\19\203")]=((matchedZone and matchedZone['chasingMe']) or false)});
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
	return CONFIG['RarityOrder'][tostring(rarityName or LUAOBFUSACTOR_DECRYPT_STR_0("\26\124\116\76\193\55", "\174\89\19\25\33"))] or 1;
end
local function selectBestFruit(myPos, monsters)
	local fruitsFolder = Services['Workspace']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\9\0\71\71\227\148", "\107\79\114\50\46\151\231"));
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
		if (child:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\27\167\166\44\186\56\165\212", "\160\89\198\213\73\234\89\215")) and (child['Name'] ~= LUAOBFUSACTOR_DECRYPT_STR_0("\120\120\183\240\204\75\82\184\241\209\64", "\165\40\17\212\158"))) then
			local pp = child:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\214\205\13\50\42\213\203\7\62\54\241", "\70\133\185\104\83")) or child:FindFirstChildWhichIsA(LUAOBFUSACTOR_DECRYPT_STR_0("\52\87\75\50\192\9\76\80\51\249\22\74\73\58\221", "\169\100\37\36\74"));
			if (pp and pp['Enabled']) then
				local ownerUid = child:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\47\144\172\85\18\178\177\85\18\174\166", "\48\96\231\194"));
				local isPersonal = ownerUid ~= nil;
				local allowedSource = (isPersonal and State['CollectPersonalFruits'] and ((ownerUid == LocalPlayer['UserId']) or State['CollectWorldFruits'])) or (not isPersonal and State['CollectWorldFruits']);
				if allowedSource then
					local rank = getRarityRank(child:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\250\91\28\36\13\193", "\227\168\58\110\77\121\184\207")));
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
								best = {[LUAOBFUSACTOR_DECRYPT_STR_0("\107\61\173\84", "\197\27\92\223\32\209\187\17")]=child,[LUAOBFUSACTOR_DECRYPT_STR_0("\19\77\204\246\19\75", "\155\99\63\163")]=pp,[LUAOBFUSACTOR_DECRYPT_STR_0("\146\222\178", "\228\226\177\193\237\217")]=child['Position'],[LUAOBFUSACTOR_DECRYPT_STR_0("\58\177\46\227", "\134\84\208\67")]=(child:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\53\190\147\85\7\130\135\81\22", "\60\115\204\230")) or child['Name']),[LUAOBFUSACTOR_DECRYPT_STR_0("\227\51\248\100", "\16\135\90\139")]=dist};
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
		if (typeof(lbl) == LUAOBFUSACTOR_DECRYPT_STR_0("\125\122\21\39\79\90\123\81", "\24\52\20\102\83\46\52")) then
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
	local resetHold = Services['Workspace']:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\246\42\50\33\27\236\32\45\32\42\202\43\50\5\27", "\111\164\79\65\68")) or ((type(Mods.FruitZones) == LUAOBFUSACTOR_DECRYPT_STR_0("\210\216\129\210\43", "\138\166\185\227\190\78")) and Mods['FruitZones']['ResetHoldAttribute'] and Services['Workspace']:GetAttribute(Mods['FruitZones'].ResetHoldAttribute));
	if (resetHold and ((resetHold - Services['Workspace']:GetServerTimeNow()) > 0) and (root['Position']['X'] < CONFIG['SafeMinX'])) then
		hum:MoveTo(Vector3.new(CONFIG.SafeStopX, root['Position'].Y, math.clamp(root['Position'].Z, -40, 40)));
		setStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\249\113\209\37\87\34\13\194\122\194\119\26\25\22\197\113\133\5\87\48\28\223\61", "\121\171\20\165\87\50\67"));
		return;
	end
	local monsters = getMonsterStatus();
	local danger, chasingMe = isHazardNearby(root.Position, monsters);
	if (danger or chasingMe) then
		hum:MoveTo(Vector3.new(CONFIG.SafeStopX, root['Position'].Y, math.clamp(root['Position'].Z, -40, 40)));
		setStatus((chasingMe and LUAOBFUSACTOR_DECRYPT_STR_0("\226\55\189\49\176\12\193\120\154\62\184\17\207\54\190\118\148\13\200\43\173\51\171\66\139\102\249\5\184\4\195", "\98\166\88\217\86\217")) or LUAOBFUSACTOR_DECRYPT_STR_0("\215\224\118\8\130\213\248\241\57\32\145\221\253\243\57\44\137\210\229\226\124\19", "\188\150\150\25\97\230"));
		return;
	end
	local target = selectBestFruit(root.Position, monsters);
	if not target then
		if (root['Position']['X'] < CONFIG['SafeMinX']) then
			hum:MoveTo(Vector3.new(CONFIG.SafeStopX, root['Position'].Y, 0));
			setStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\237\136\86\22\5\227\221\201\86\12\76\222\219\143\90\66\54\226\212\140\31\74\2\226\154\159\94\14\5\233\154\143\77\23\5\249\147", "\141\186\233\63\98\108"));
		else
			setStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\194\233\45\184\43\248\228\43\246\48\255\230\35\181\46\244\238\108\172\42\255\239\63\248\107\191", "\69\145\138\76\214"));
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
			setStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\67\219\140\136\179\31\126\200\201", "\118\16\175\233\233\223") .. tostring(target.name));
		end
	elseif ((now - Cache['LastMoveTo']) >= 0.15) then
		Cache['LastMoveTo'] = now;
		hum:MoveTo(Vector3.new(target['pos'].X, root['Position'].Y, target['pos'].Z));
		setStatus(string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\166\139\35\178\224\140\61\198\218\117\254\253\203\53\206\202\101\189\227\194", "\29\235\228\85\219\142\235"), tostring(target.name), dist));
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
	local onTm = LocalPlayer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\18\218\142\207\114\79\35\95\52\216\182", "\50\93\180\218\189\23\46\71")) == true;
	if not onTm then
		local myPlot = getMyPlot();
		if myPlot then
			local belt = nil;
			if ((type(Mods.Speed) == LUAOBFUSACTOR_DECRYPT_STR_0("\202\165\89\64\65", "\40\190\196\59\44\36\188")) and (type(Mods['Speed'].GetBelt) == LUAOBFUSACTOR_DECRYPT_STR_0("\58\80\210\183\238\116\2\50", "\109\92\37\188\212\154\29")) and (type(Mods.TreadmillLadder) == LUAOBFUSACTOR_DECRYPT_STR_0("\16\238\166\207\52", "\58\100\143\196\163\81"))) then
				local lvlOk, lvl = pcall(Mods['TreadmillLadder'].GetLevel, LocalPlayer);
				local beltOk, res = pcall(Mods['Speed'].GetBelt, myPlot, (lvlOk and lvl) or 0);
				if (beltOk and (typeof(res) == LUAOBFUSACTOR_DECRYPT_STR_0("\51\76\48\183\62\71\230\11", "\110\122\34\67\195\95\41\133")) and res:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\87\176\72\79\230\116\163\79", "\182\21\209\59\42"))) then
					belt = res;
				end
			end
			if belt then
				if ((now - Cache['LastMoveTo']) >= 0.25) then
					Cache['LastMoveTo'] = now;
					hum:MoveTo(belt['Position'] + Vector3.new(0, 3, 0));
				end
			else
				local tm = myPlot:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\131\69\192\28\37\179\190\91\201\46\36\185\186\82\203\9", "\222\215\55\165\125\65"));
				local sign = tm and tm:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\31\216\193\20", "\42\76\177\166\122\146\161\141"));
				local part = sign and sign:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\149\139\23\218", "\22\197\234\101\174\25"));
				local pp = part and part:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\25\38\160\221\114\162\222\138\33\4\183\211\123\191\195", "\230\77\84\197\188\22\207\183"));
				if (pp and pp:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\201\6\201\228\133\172\249\33\224\36\212\243\129\177\228", "\85\153\116\166\156\236\193\144")) and pp['Enabled']) then
					local dist = (part['Position'] - root['Position'])['Magnitude'];
					if (dist <= math.max(8, pp['MaxActivationDistance'] - 1)) then
						if ((now - Cache['LastPromptFire']) >= 0.4) then
							Cache['LastPromptFire'] = now;
							triggerPrompt(pp);
						end
					elseif ((now - Cache['LastMoveTo']) >= 0.25) then
						Cache['LastMoveTo'] = now;
						hum:MoveTo(Vector3.new(part['Position'].X, root['Position'].Y, part['Position'].Z));
					end
				elseif tm then
					local okP, piv = pcall(tm.GetPivot, tm);
					if (okP and ((now - Cache['LastMoveTo']) >= 0.25)) then
						Cache['LastMoveTo'] = now;
						hum:MoveTo(piv['Position'] + Vector3.new(0, 3, 0));
					end
				end
			end
		end
	elseif ((now - Cache['LastTapFire']) >= 0.08) then
		Cache['LastTapFire'] = now;
		fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\144\242\72\178\224\13\173\236\65\135\229\16\130\245\65\191", "\96\196\128\45\211\132"));
	end
end
if ((type(Mods.Network) == LUAOBFUSACTOR_DECRYPT_STR_0("\33\140\121\83\215", "\184\85\237\27\63\178\207\212")) and (type(Mods['Network'].OnEvent) == LUAOBFUSACTOR_DECRYPT_STR_0("\14\76\7\92\28\80\6\81", "\63\104\57\105"))) then
	pcall(function()
		table.insert(State.Connections, Mods['Network'].OnEvent(LUAOBFUSACTOR_DECRYPT_STR_0("\63\149\161\69\15\138\173\72\7\168\182\70", "\36\107\231\196"), function(orb)
			if (State['Unloaded'] or not State['AutoClaimOrbs']) then
				return;
			end
			if ((type(orb) == LUAOBFUSACTOR_DECRYPT_STR_0("\73\180\160\139\88", "\231\61\213\194")) and orb['Id'] and not orb['X50']) then
				task.delay(0.12, function()
					if (not State['Unloaded'] and State['AutoClaimOrbs']) then
						fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\61\191\56\114\13\160\52\127\5\130\47\113\42\161\60\122\4", "\19\105\205\93"), orb.Id);
					end
				end);
			end
		end));
	end);
end
local function stepBoosts(now)
	if (State['AutoClaimSpeedBolt'] and ((now - Cache['LastBoltFire']) >= 2.6)) then
		if ((LocalPlayer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\134\6\234\147\58\168\12\211\136\51\165", "\95\201\104\190\225")) ~= true) and (LocalPlayer:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\156\199\206\217\130\196\197\203", "\174\207\171\161")) ~= true)) then
			Cache['LastBoltFire'] = now;
			fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\206\242\12\250\245\228\253\251\8\247\218\216\225\234", "\183\141\158\109\147\152"));
		end
	end
end
local function equipAnyFruitTool()
	local char, hum = getMyCharacter();
	if not (char and hum) then
		return nil;
	end
	local held = char:FindFirstChildWhichIsA(LUAOBFUSACTOR_DECRYPT_STR_0("\24\6\233\0", "\108\76\105\134"));
	if (held and held:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\205\215\164\232\218\197\196\188\228", "\174\139\165\209\129"))) then
		return held;
	end
	local bp = LocalPlayer:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\129\178\225\202\214\2\115\115", "\24\195\211\130\161\166\99\16"));
	if bp then
		for _, tool in ipairs(bp:GetChildren()) do
			if (tool:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\114\12\230\32", "\118\38\99\137\76\51")) and tool:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\219\52\16\27\29\14\252\43\0", "\64\157\70\101\114\105"))) then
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
			local bs = myPlot:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\98\169\165\250\35\80\169\176\237", "\112\32\200\199\131"));
			if (State['AutoRollBaby'] and ((now - Cache['LastBabyRoll']) >= 0.6)) then
				local data = myPlot:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\8\81\72\185", "\66\76\48\60\216\163\203"));
				local br = data and data:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\152\135\123\234\109\203\55\175\138\109", "\68\218\230\25\147\63\174"));
				if (not br or (br['Value'] == "")) then
					Cache['LastBabyRoll'] = now;
					fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\143\43\81\85\148\184\62\71\67\184\157\56\86\95\165", "\214\205\74\51\44"));
				end
			end
			if (State['AutoBuyBaby'] and bs and ((now - Cache['LastBabyBuy']) >= 0.45)) then
				local center = bs:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\216\77\224\229\68\234\77\245\242\71\245\69\236\232", "\23\154\44\130\156")) and bs['BabySpawnPoint']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\50\163\163\186\51\1", "\115\113\198\205\206\86"));
				local anchor = center and center:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\166\66\231\106\150\88\243\74\144\118\240\89\140\88\236", "\58\228\55\158"));
				local buyPrompt = anchor and anchor:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\150\156\201", "\85\212\233\176\78\92\205"));
				if (buyPrompt and buyPrompt:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\122\74\135\250\67\85\129\246\83\104\154\237\71\72\156", "\130\42\56\232")) and buyPrompt['Enabled']) then
					Cache['LastBabyBuy'] = now;
					triggerPrompt(buyPrompt);
				end
			end
		end
	end
	if ((State['AutoFeedPets'] or State['AutoEvolvePets']) and (type(Mods.PetRenderer) == LUAOBFUSACTOR_DECRYPT_STR_0("\254\180\38\239\69", "\95\138\213\68\131\32")) and (type(Mods['PetRenderer'].GetAll) == LUAOBFUSACTOR_DECRYPT_STR_0("\44\61\175\64\98\35\39\175", "\22\74\72\193\35"))) then
		local ok, pets = pcall(Mods['PetRenderer'].GetAll);
		if (ok and (type(pets) == LUAOBFUSACTOR_DECRYPT_STR_0("\56\120\230\84\41", "\56\76\25\132"))) then
			for _, pet in pairs(pets) do
				if ((type(pet) == LUAOBFUSACTOR_DECRYPT_STR_0("\74\192\169\42\202", "\175\62\161\203\70")) and (pet['OwnerUserId'] == LocalPlayer['UserId']) and pet['PetKey']) then
					if (State['AutoEvolvePets'] and (type(Mods.Evolution) == LUAOBFUSACTOR_DECRYPT_STR_0("\40\220\193\31\48", "\85\92\189\163\115")) and (type(Mods['Evolution'].IsReady) == LUAOBFUSACTOR_DECRYPT_STR_0("\47\185\62\59\61\165\63\54", "\88\73\204\80"))) then
						local rOk, ready = pcall(Mods['Evolution'].IsReady, pet.PetName, pet.Evolution, pet.Xp);
						if (rOk and ready and ((now - Cache['LastEvolve']) >= 0.5)) then
							Cache['LastEvolve'] = now;
							fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\11\149\31\74\63\223\30\134\4", "\186\78\227\112\38\73"), pet.PetKey);
						end
					end
					if (State['AutoFeedPets'] and ((now - Cache['LastFeed']) >= 0.25) and (type(Mods.Evolution) == LUAOBFUSACTOR_DECRYPT_STR_0("\232\86\255\89\86", "\26\156\55\157\53\51"))) then
						local canFeedOk, canFeed = pcall(Mods['Evolution'].CanFeed, pet.Evolution);
						local readyOk, isReady = pcall(Mods['Evolution'].IsReady, pet.PetName, pet.Evolution, pet.Xp);
						if (canFeedOk and canFeed and not (readyOk and isReady)) then
							local tool = equipAnyFruitTool();
							if tool then
								Cache['LastFeed'] = now;
								fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\170\221\19\221\136\85\152", "\48\236\184\118\185\216"), pet.PetKey);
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
			fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\213\177\86\51\202\22\224\174\67", "\84\133\221\55\80\175"));
			didUpgrade = true;
		end
		if State['AutoUpgradeLuck'] then
			fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\145\242\39\173\242\76\186\245\37\162\194", "\60\221\135\68\198\167"));
			didUpgrade = true;
		end
		if State['AutoUpgradeTreadmill'] then
			fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\219\173\255\145\67\221\235\137\234\134\67\221\227\180\244\143", "\185\142\221\152\227\34"));
			didUpgrade = true;
		end
		if State['AutoBuyPetSlot'] then
			fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\122\208\78\202\70\39\196\84\202\67", "\151\56\165\55\154\35\83"));
			didUpgrade = true;
		end
		if State['AutoClaimOfflineCash'] then
			fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\131\79\4\231\173\108\3\232\172\74\11\235\131\66\22\230", "\142\192\35\101"));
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
	local fruitsFolder = Services['Workspace']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\240\103\60\170\243\159", "\118\182\21\73\195\135\236\204"));
	local seen = {};
	if fruitsFolder then
		local count = 0;
		for _, child in ipairs(fruitsFolder:GetChildren()) do
			count = count + 1;
			if (count > CONFIG['MaxLoopItems']) then
				break;
			end
			if (child:IsA(LUAOBFUSACTOR_DECRYPT_STR_0("\42\61\9\69\52\12\239\28", "\157\104\92\122\32\100\109")) and (child['Name'] ~= LUAOBFUSACTOR_DECRYPT_STR_0("\147\175\204\196\52\36\174\167\172\178\199", "\203\195\198\175\170\93\71\237"))) then
				local rar = child:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\28\74\44\220\69\8", "\156\78\43\94\181\49\113"));
				if (getRarityRank(rar) >= State['EspMinRarityIdx']) then
					seen[child] = true;
					local slot = Cache['FruitEspSlots'][child];
					if not slot then
						slot = {[LUAOBFUSACTOR_DECRYPT_STR_0("\126\233\198\166\7", "\25\18\136\164\195\107\35")]=makeDrawing(LUAOBFUSACTOR_DECRYPT_STR_0("\220\40\177\91", "\216\136\77\201\47\18\220\161")),[LUAOBFUSACTOR_DECRYPT_STR_0("\37\229\44\210\4\213\133\37\248", "\226\77\140\75\186\104\188")]=Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\145\199\215\55\67\176\201\216\43", "\47\217\174\176\95"))};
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
							local fn = child:GetAttribute(LUAOBFUSACTOR_DECRYPT_STR_0("\158\207\99\11\166\122\121\43\189", "\70\216\189\22\98\210\52\24")) or child['Name'];
							slot['label']['Text'] = string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\225\154\176\186\147\159\204\227\207\150\222\210\234", "\179\186\191\195\231"), tostring(rar or LUAOBFUSACTOR_DECRYPT_STR_0("\218\48\21\233\246\49", "\132\153\95\120")), tostring(fn), dist);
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
			slot = {[LUAOBFUSACTOR_DECRYPT_STR_0("\189\179\12\40\251", "\192\209\210\110\77\151\186")]=makeDrawing(LUAOBFUSACTOR_DECRYPT_STR_0("\212\6\58\253", "\164\128\99\66\137\159")),[LUAOBFUSACTOR_DECRYPT_STR_0("\8\128\238\182\12\128\238\182\20", "\222\96\233\137")]=Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\145\186\160\23\132\250\247\177\167", "\144\217\211\199\127\232\147"))};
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
				slot['label']['Text'] = string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\189\60\126\19\144\86\63\4\189\43\51", "\36\152\79\94\72\181\37\98"), tostring(m.name), (m['sleeping'] and LUAOBFUSACTOR_DECRYPT_STR_0("\228\244\98\26\231", "\95\183\184\39")) or LUAOBFUSACTOR_DECRYPT_STR_0("\148\8\198\13\113", "\98\213\95\135\70\52\224"), dist);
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
			local root = plr['Character']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\214\182\196\118\90\241\170\205\69\91\241\183\249\118\70\234", "\52\158\195\169\23"));
			if root then
				seen[plr] = true;
				local slot = Cache['PlayerEspSlots'][plr];
				if not slot then
					slot = {[LUAOBFUSACTOR_DECRYPT_STR_0("\118\189\48\113\138", "\235\26\220\82\20\230\85\27")]=makeDrawing(LUAOBFUSACTOR_DECRYPT_STR_0("\188\164\241\214", "\20\232\193\137\162")),[LUAOBFUSACTOR_DECRYPT_STR_0("\42\214\194\174\235\133\16\121\54", "\17\66\191\165\198\135\236\119")]=Instance.new(LUAOBFUSACTOR_DECRYPT_STR_0("\39\166\169\27\243\225\235\217\27", "\177\111\207\206\115\159\136\140"))};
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
						slot['label']['Text'] = string.format(LUAOBFUSACTOR_DECRYPT_STR_0("\64\154\80\92\145\75\82\76", "\63\101\233\112\116\180\47"), plr['DisplayName'] or plr['Name'], dist);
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
	if (targetName == LUAOBFUSACTOR_DECRYPT_STR_0("\238\34\173\34\244\57\215", "\86\163\91\141\114\152")) then
		local plot = getMyPlot();
		local bp = plot and plot:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\113\10\103\118\42\95\10\96\118", "\90\51\107\20\19"));
		if bp then
			destPos = bp['Position'] + Vector3.new(0, 4, 0);
		end
	elseif (targetName == LUAOBFUSACTOR_DECRYPT_STR_0("\190\245\137\227\125\175\255\138\251\53", "\93\237\144\229\143")) then
		local b = Services['Workspace']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\55\249\255\13\3\85", "\38\117\150\144\121\107")) and Services['Workspace']['Booths']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\30\190\226\54", "\90\77\219\142"));
		if b then
			destPos = b:GetPivot()['Position'] + Vector3.new(0, 3, 5);
		end
	elseif (targetName == LUAOBFUSACTOR_DECRYPT_STR_0("\210\22\32\48\64\20\58\196\11\46\45\68", "\26\134\100\65\89\44\103")) then
		local b = Services['Workspace']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\211\236\63\55\172\226", "\196\145\131\80\67")) and Services['Workspace']['Booths']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\42\162\7\1\20\251", "\136\126\208\102\104\120"));
		if b then
			destPos = b:GetPivot()['Position'] + Vector3.new(0, 3, 5);
		end
	elseif (targetName == LUAOBFUSACTOR_DECRYPT_STR_0("\94\159\221\74\160\92\125\124\121\137\198\74\161\87", "\49\24\234\174\35\207\50\93")) then
		local f = Services['Workspace']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\42\231\243\139\101\5\253\243\137\125\31", "\17\108\146\157\232")) and Services['Workspace']['Functionals']:FindFirstChild(LUAOBFUSACTOR_DECRYPT_STR_0("\109\214\7\228\32\166", "\200\43\163\116\141\79"));
		if f then
			destPos = f:GetPivot()['Position'] + Vector3.new(0, 3, 5);
		end
	elseif (targetName == LUAOBFUSACTOR_DECRYPT_STR_0("\140\55\59\134\240\209\237\171\36\60\141\179\241", "\131\223\86\93\227\208\148")) then
		destPos = Vector3.new(CONFIG.SafeStopX, CONFIG['GroundY'] + 3, 0);
	end
	if (destPos and (destPos['X'] >= CONFIG['SafeMinX'])) then
		root['AssemblyLinearVelocity'] = Vector3.new();
		char:PivotTo(CFrame.new(destPos));
	end
end
local window = HubUI.CreateHub({[LUAOBFUSACTOR_DECRYPT_STR_0("\196\68\187\179\51\180\238\64", "\213\131\37\214\214\125")]=LUAOBFUSACTOR_DECRYPT_STR_0("\3\61\42\179\247\35\107\4\255\209\35\63", "\129\70\75\69\223"),[LUAOBFUSACTOR_DECRYPT_STR_0("\97\202\254\236\79\231\73\217\231", "\143\38\171\147\137\28")]=LUAOBFUSACTOR_DECRYPT_STR_0("\245\148\182\255\21\230\148\241\194\137\246\23", "\180\176\226\217\147\99\131"),[LUAOBFUSACTOR_DECRYPT_STR_0("\229\188\61\20\218\182\33", "\103\179\217\79")]=LUAOBFUSACTOR_DECRYPT_STR_0("\27\249\76", "\195\42\215\124\181\33\236"),[LUAOBFUSACTOR_DECRYPT_STR_0("\57\86\48\57\41\253\38\92\46", "\152\109\57\87\94\69")]=Enum['KeyCode']['RightShift'],[LUAOBFUSACTOR_DECRYPT_STR_0("\222\194\3\141\191\223\81", "\200\153\183\106\195\222\178\52")]=LUAOBFUSACTOR_DECRYPT_STR_0("\17\234\141\48\71\67\26\246\138\26\92\83", "\58\82\131\232\93\41")});
if not window then
	pcall(function()
		HighlightFolder:Destroy();
	end);
	return;
end
local tabFarm = window:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\165\86\194\24", "\95\227\55\176\117\61"), "F");
local cardFruits = window:CreateModuleCard(tabFarm, {[LUAOBFUSACTOR_DECRYPT_STR_0("\54\127\46\78", "\203\120\30\67\43")]=LUAOBFUSACTOR_DECRYPT_STR_0("\208\48\89\224\153\210\42\65\227\220\242\49\13\201\203\228\44\89\252", "\185\145\69\45\143"),[LUAOBFUSACTOR_DECRYPT_STR_0("\174\26\10\165", "\188\234\127\121\198")]=LUAOBFUSACTOR_DECRYPT_STR_0("\20\55\20\138\44\114\3\130\44\58\26\141\63\114\26\141\120\39\29\143\55\49\24\134\60\114\9\140\54\55\0\195\126\114\30\140\54\33\7\134\42\114\23\140\60\53\22", "\227\88\82\115"),[LUAOBFUSACTOR_DECRYPT_STR_0("\107\30\169\148\21\122\87\28\178", "\19\35\127\218\199\98")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\52\250\25\209\8\250\30\247\15", "\130\124\155\106")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\252\197\255\187\170\247\112\140\193\202\226\186\176", "\223\181\171\150\207\195\150\28")]=LUAOBFUSACTOR_DECRYPT_STR_0("\101\62\239\171", "\105\44\90\131\206"),[LUAOBFUSACTOR_DECRYPT_STR_0("\214\238\187\173\1\63\243\207\188", "\94\159\128\210\217\104")]=State['AutoCollectFruits'],[LUAOBFUSACTOR_DECRYPT_STR_0("\117\225\22\190\81\123\252\126", "\26\48\153\102\223\63\31\153")]=true,[LUAOBFUSACTOR_DECRYPT_STR_0("\45\78\206\251\3\78\234\246\6", "\147\98\32\141")]=function(v)
	State['AutoCollectFruits'] = v;
	if not v then
		setStatus(LUAOBFUSACTOR_DECRYPT_STR_0("\49\71\239\207", "\43\120\35\131\170\102\54"));
	end
end});
Cache['StatusLabel'] = cardFruits;
cardFruits:AddDropdownRow(LUAOBFUSACTOR_DECRYPT_STR_0("\121\15\137\246\131\162\145\93\18\199\132\164\162\141\64\31", "\228\52\102\231\214\197\208"), CONFIG.RarityNames, State.MinFruitRarityIdx, function(idx)
	State['MinFruitRarityIdx'] = idx or 1;
end);
cardFruits:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\45\244\112\203\230\203\46\217\12\236\113\138\204\153\12\223\10\243", "\182\126\128\21\170\138\235\121"), State.CollectWorldFruits, function(v)
	State['CollectWorldFruits'] = v;
end);
cardFruits:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\187\223\39\245\137\29\49\10\203\252\39\243\143\7\35", "\102\235\186\85\134\230\115\80"), State.CollectPersonalFruits, function(v)
	State['CollectPersonalFruits'] = v;
end);
cardFruits:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\118\26\49\86\118\148\3\64\13\53\90\50\249\45\89\31\42\90\96\199", "\66\55\108\94\63\18\180"), State.AvoidAwakeMonsters, function(v)
	State['AvoidAwakeMonsters'] = v;
end);
local cardTreadmill = window:CreateModuleCard(tabFarm, {[LUAOBFUSACTOR_DECRYPT_STR_0("\58\140\136\50", "\57\116\237\229\87\71")]=LUAOBFUSACTOR_DECRYPT_STR_0("\158\163\232\230\115\227\78\166\189\173\161\55\221\87\175\180\233", "\39\202\209\141\135\23\142"),[LUAOBFUSACTOR_DECRYPT_STR_0("\219\54\26\9", "\152\159\83\105\106\82")]=LUAOBFUSACTOR_DECRYPT_STR_0("\160\211\69\253\137\104\147\195\80\246\196\85\141\202\29\178\235\83\142\213\69\178\230\78\131\213\17\180\137\111\145\195\84\246\235\83\141\210\66", "\60\225\166\49\146\169"),[LUAOBFUSACTOR_DECRYPT_STR_0("\7\31\60\25\22\14\59\29\39", "\103\79\126\79\74\97")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\159\103\195\114\80\30\191\123", "\122\218\31\179\19\62")]=true});
cardTreadmill:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\146\195\217\206\137\149\87\182\215\201\204\192\173\73", "\37\211\182\173\161\169\193"), State.AutoTreadmill, function(v)
	State['AutoTreadmill'] = v;
end);
cardTreadmill:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\214\47\89\214\104\88\181\246\51\64\153\10\116\182\228\46\13\246\58\121\170\183\114\107\203\45\126\240", "\217\151\90\45\185\72\27"), State.AutoClaimOrbs, function(v)
	State['AutoClaimOrbs'] = v;
end);
cardTreadmill:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\226\105\243\29\22\224\112\230\27\91\131\79\247\23\83\199\94\232\30\66", "\54\163\28\135\114"), State.AutoClaimSpeedBolt, function(v)
	State['AutoClaimSpeedBolt'] = v;
end);
local tabPets = window:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\24\222\73\145", "\31\72\187\61\226\46"), "P");
local cardPetCare = window:CreateModuleCard(tabPets, {[LUAOBFUSACTOR_DECRYPT_STR_0("\237\7\78\215", "\68\163\102\35\178\39\30")]=LUAOBFUSACTOR_DECRYPT_STR_0("\152\117\223\195\79\245\166\7\177\124\204\194\67\243\195\51\191\114\211\194\16", "\113\222\16\186\167\99\213\227"),[LUAOBFUSACTOR_DECRYPT_STR_0("\10\11\232\245", "\150\78\110\155")]=LUAOBFUSACTOR_DECRYPT_STR_0("\164\208\51\238\228\56\186\69\129\137\103\196\178\17\179\86\128\137\103\211\171\18\179\0\195\133\5\244\189", "\32\229\165\71\129\196\126\223"),[LUAOBFUSACTOR_DECRYPT_STR_0("\235\136\215\178\150\220\215\138\204", "\181\163\233\164\225\225")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\117\147\46\118\94\143\59\115", "\23\48\235\94")]=true});
cardPetCare:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\93\207\204\82\23\21\215\121\222\152\117\82\63\214\51\248\217\90\23\21\192\105\211\204\78", "\178\28\186\184\61\55\83"), State.AutoFeedPets, function(v)
	State['AutoFeedPets'] = v;
end);
cardPetCare:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\229\216\83\51\178\43\227\203\193\81\57\178\60\240\197\201\94\124\194\11\225\215", "\149\164\173\39\92\146\110"), State.AutoEvolvePets, function(v)
	State['AutoEvolvePets'] = v;
end);
cardPetCare:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\210\50\4\16\90\41\252\43\28\95\56\26\241\62", "\123\147\71\112\127\122"), State.AutoRollBaby, function(v)
	State['AutoRollBaby'] = v;
end);
cardPetCare:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\237\216\150\126\6\238\216\155\49\100\205\207\155", "\38\172\173\226\17"), State.AutoBuyBaby, function(v)
	State['AutoBuyBaby'] = v;
end);
local cardUpgrades = window:CreateModuleCard(tabPets, {[LUAOBFUSACTOR_DECRYPT_STR_0("\99\16\33\234", "\143\45\113\76")]=LUAOBFUSACTOR_DECRYPT_STR_0("\136\180\19\40\248\254\92\9\168\191\14\61\188\189\15", "\92\216\216\124"),[LUAOBFUSACTOR_DECRYPT_STR_0("\127\55\191\67", "\157\59\82\204\32")]=LUAOBFUSACTOR_DECRYPT_STR_0("\25\43\247\245\169\200\198\168\120\13\239\245\253\249\159\241\20\43\224\241\169\172\147\133\42\59\226\254\228\227\223\189", "\209\88\94\131\154\137\138\179"),[LUAOBFUSACTOR_DECRYPT_STR_0("\0\160\215\79\9\42\37\33\32", "\66\72\193\164\28\126\67\81")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\194\52\184\89\40\114\226\40", "\22\135\76\200\56\70")]=true});
cardUpgrades:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\172\37\236\43\29\209\129\49\251\33\29\195\136\35\236\100\109\228\153\35", "\129\237\80\152\68\61"), State.AutoPlaceBest, function(v)
	State['AutoPlaceBest'] = v;
end);
cardUpgrades:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\112\189\16\252\92\34\72\86\186\5\247\25\87\116\68\171\15", "\56\49\200\100\147\124\119"), State.AutoUpgradeLuck, function(v)
	State['AutoUpgradeLuck'] = v;
end);
cardUpgrades:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\237\43\171\255\140\11\175\247\222\63\187\245\140\10\173\245\205\58\178\249\192\50", "\144\172\94\223"), State.AutoUpgradeTreadmill, function(v)
	State['AutoUpgradeTreadmill'] = v;
end);
cardUpgrades:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\5\26\182\72\100\45\183\94\100\63\167\83\100\60\174\72\48", "\39\68\111\194"), State.AutoBuyPetSlot, function(v)
	State['AutoBuyPetSlot'] = v;
end);
cardUpgrades:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\247\179\243\200\57\148\218\167\238\202\57\152\208\160\235\206\119\178\150\133\230\212\113", "\215\182\198\135\167\25"), State.AutoClaimOfflineCash, function(v)
	State['AutoClaimOfflineCash'] = v;
end);
local tabVis = window:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\187\64\249\93\140\69\249", "\40\237\41\138"), "V");
local cardEsp = window:CreateModuleCard(tabVis, {[LUAOBFUSACTOR_DECRYPT_STR_0("\233\117\247\253", "\42\167\20\154\152")]=LUAOBFUSACTOR_DECRYPT_STR_0("\111\205\146\2\94\55\79\236\174\67\104\50", "\65\42\158\194\34\17"),[LUAOBFUSACTOR_DECRYPT_STR_0("\62\34\65\15", "\142\122\71\50\108\77\141\123")]=LUAOBFUSACTOR_DECRYPT_STR_0("\51\176\234\17\47\6\238\191\57\44\20\169\250\88\22\26\172\236\12\62\7\177\191\94\123\37\174\254\1\62\7\177", "\91\117\194\159\120"),[LUAOBFUSACTOR_DECRYPT_STR_0("\50\28\45\43\34\248\48\25\21", "\68\122\125\94\120\85\145")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\50\4\223\95\198\221\191\19", "\218\119\124\175\62\168\185")]=true});
cardEsp:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\131\226\93\205\177\176\109\247\149", "\164\197\144\40"), State.FruitEsp, function(v)
	State['FruitEsp'] = v;
end);
cardEsp:AddDropdownRow(LUAOBFUSACTOR_DECRYPT_STR_0("\166\195\154\203\240\191\141\176\152\138\207\191\151\233", "\214\227\144\202\235\189"), CONFIG.RarityNames, State.EspMinRarityIdx, function(idx)
	State['EspMinRarityIdx'] = idx or 1;
end);
cardEsp:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\192\170\137\104\4\182\65\124\200\150\183\59\88\128\95\57\232\181\200\90\7\178\88\57\164", "\92\141\197\231\27\112\211\51"), State.MonsterEsp, function(v)
	State['MonsterEsp'] = v;
end);
cardEsp:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\214\243\139\186\212\244\191\175\144\225", "\177\134\159\234\195"), State.PlayerEsp, function(v)
	State['PlayerEsp'] = v;
end);
local tabMove = window:CreateTab(LUAOBFUSACTOR_DECRYPT_STR_0("\144\228\41\165", "\169\221\139\95\192"), "M");
local cardMove = window:CreateModuleCard(tabMove, {[LUAOBFUSACTOR_DECRYPT_STR_0("\240\138\114\58", "\70\190\235\31\95\66")]=LUAOBFUSACTOR_DECRYPT_STR_0("\137\227\28\227\165\150\237\25\233\232\181\246\19\233\235\250\164\90\210\224\182\231\10\233\247\174\241", "\133\218\130\122\134"),[LUAOBFUSACTOR_DECRYPT_STR_0("\24\250\240\199", "\88\92\159\131\164\188\195")]=LUAOBFUSACTOR_DECRYPT_STR_0("\178\43\172\91\210\232\201\147\110\158\69\195\226\251\140\39\177\76\151\173\157\147\43\173\93\210\249\157\147\62\186\78\211\171\222\129\62", "\189\224\78\223\43\183\139"),[LUAOBFUSACTOR_DECRYPT_STR_0("\6\253\153\37\214\39\232\137\30", "\161\78\156\234\118")]=false,[LUAOBFUSACTOR_DECRYPT_STR_0("\130\175\217\221\169\179\204\216", "\188\199\215\169")]=true});
cardMove:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\203\8\83\112\219\236\12\90\127\168\211\31\90\105\250\245\13\90", "\136\156\105\63\27"), State.SpeedOverride, function(v)
	State['SpeedOverride'] = v;
end);
cardMove:AddStepperRow(LUAOBFUSACTOR_DECRYPT_STR_0("\44\141\117\63\40\156\124\49\31", "\84\123\236\25"), 16, 150, State.CustomWalkSpeed, function(v)
	State['CustomWalkSpeed'] = v;
end);
cardMove:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\211\135\171\26\188\245\228\132\234\59\169\178\249\159\234\58\173\173\176\184\186\18\169\177", "\213\144\235\202\119\204"), State.ClampLegitSpeed, function(v)
	State['ClampLegitSpeed'] = v;
end);
cardMove:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\10\22\216\35\38\42\89\38\88\244\63\37\51", "\45\67\120\190\74\72\67"), State.InfiniteJump, function(v)
	State['InfiniteJump'] = v;
end);
cardMove:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\20\39\225\160\233\135\252\253\122\98\192\188\185\184\226\230\52", "\137\64\66\141\197\153\232\142"), LUAOBFUSACTOR_DECRYPT_STR_0("\36\223", "\232\99\176\66\198"), function()
	safeLobbyTeleport(LUAOBFUSACTOR_DECRYPT_STR_0("\193\56\104\54\119\130\237", "\76\140\65\72\102\27\237\153"));
end);
cardMove:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\126\223\26\215\199\14\172\94\128\86\225\214\7\187\10\255\24\198\197\0\176\73\223", "\222\42\186\118\178\183\97"), LUAOBFUSACTOR_DECRYPT_STR_0("\122\227", "\234\61\140\36"), function()
	safeLobbyTeleport(LUAOBFUSACTOR_DECRYPT_STR_0("\18\220\188\119\79\4\211\174\96\14\47\222\191", "\111\65\189\218\18"));
end);
cardMove:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\119\78\23\48\27\83\189\87\17\91\6\14\80\163\3\105\20\58\31\84", "\207\35\43\123\85\107\60"), LUAOBFUSACTOR_DECRYPT_STR_0("\87\165", "\25\16\202\192\138"), function()
	safeLobbyTeleport(LUAOBFUSACTOR_DECRYPT_STR_0("\206\206\161\238\233\214\242\196\185\234", "\148\157\171\205\130\201"));
end);
cardMove:AddActionRow(LUAOBFUSACTOR_DECRYPT_STR_0("\23\209\120\44\193\249\49\192\46\105\247\227\48\221\123\39\145\219\34\215\124\32\223\243", "\150\67\180\20\73\177"), LUAOBFUSACTOR_DECRYPT_STR_0("\170\23", "\45\237\120\122"), function()
	safeLobbyTeleport(LUAOBFUSACTOR_DECRYPT_STR_0("\241\253\177\37\216\230\226\1\214\235\170\37\217\237", "\76\183\136\194"));
end);
cardMove:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\82\239\225\61\16\96\0\114\227\247\120\96\74\0\105\166\173\30\96\124\93", "\116\26\134\133\88\48\47"), State.HideOtherPets, function(v)
	State['HideOtherPets'] = v;
	fireNet(LUAOBFUSACTOR_DECRYPT_STR_0("\43\209\164\229\169\119\45\196\180\240\180\124\25", "\18\126\161\192\132\221"), LUAOBFUSACTOR_DECRYPT_STR_0("\105\33\171\19\121\75\32\171\22\102\90\60\189", "\54\63\72\206\100"), not v);
end);
cardMove:AddToggleRow(LUAOBFUSACTOR_DECRYPT_STR_0("\233\87\81\115\168\90\238\114", "\27\168\57\37\26\133"), State.AntiAfk, function(v)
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
