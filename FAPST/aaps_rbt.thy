theory aaps_rbt
  imports "HOL-Data_Structures.Tree2"
          "HOL-Data_Structures.AList_Upd_Del"
          "HOL-Data_Structures.Cmp"
          "HOL-Data_Structures.Isin2"
          "HOL-Data_Structures.Lookup2"
begin

datatype tcolor = Red | Black
datatype count = nat

definition Max :: nat where
  "Max \<equiv> 500"

type_synonym 'k psrbt = "(('k \<times> nat) \<times> (tcolor \<times> ('k \<times> nat))) tree"
type_synonym 'k apst = "'k psrbt \<times> nat"


abbreviation R where "R mkp l a r \<equiv> Node l (a, Red,mkp) r"
abbreviation B where "B mkp l a r \<equiv> Node l (a, Black,mkp) r"

definition "max2 \<equiv> \<lambda>(k,p) (k',p'). if p\<ge>p' then (k,p) else (k',p')"

definition "max_kp mkp a l r \<equiv> case (l,r) of
  (Leaf,Leaf) \<Rightarrow> max2  mkp a
| (Leaf,Node _ (_, (_, kpr) ) _) \<Rightarrow> max2 mkp (max2 a kpr)
| (Node _ (_, (_,kpl) ) _,Leaf) \<Rightarrow> max2 mkp (max2 a kpl)
| (Node _ (_, (_,kpl)) _,Node _ (_, (_, kpr)) _) \<Rightarrow> max2 mkp (max2 a (max2 kpl kpr))"

(*definition "mkNode  l a r \<equiv> Node l (a, (max_kp a l r)) r"*)

definition "mkNode c mkp l a r \<equiv> Node l (a, (c,(max_kp mkp a l r))) r"

definition mk1::"tcolor \<Rightarrow> ((nat \<times> nat) \<times> tcolor \<times> nat \<times> nat) tree \<Rightarrow> nat \<times> nat \<Rightarrow> ((nat \<times> nat) \<times> tcolor \<times> nat \<times> nat) tree \<Rightarrow> nat \<times> nat \<Rightarrow> ((nat \<times> nat) \<times> tcolor \<times> nat \<times> nat) tree"where
"mk1 c l a r mkp \<equiv> Node l (a, (c,(max_kp mkp a l r))) r"


abbreviation "mkR \<equiv> mkNode Red"
abbreviation "mkB \<equiv> mkNode Black"

definition is_max2 :: "(_\<times>'a::linorder) \<Rightarrow> (_\<times>'a) set \<Rightarrow> bool" where
"is_max2 x xs \<equiv> x\<in>xs \<and> (\<forall>y\<in>xs. snd x \<ge> snd y)"

definition is_max3 :: "(_\<times>'a::linorder) \<Rightarrow> (_\<times>'a) set \<Rightarrow> bool" where
"is_max3 x xs \<equiv> x\<in>xs \<and> (\<forall>y\<in>xs. snd x > snd y)"

fun baliL :: "'k psrbt \<Rightarrow> 'k\<times>nat \<Rightarrow> 'k psrbt \<Rightarrow> 'k psrbt" 
  where
  "baliL (R _ (R _ t1 a1 t2) a2 t3) a3 t4 = mkR a2 (mkB a1 t1 a1 t2) a2 (mkB a3 t3 a3 t4)"
| "baliL (R _ t1 a1 (R _ t2 a2 t3)) a3 t4 = mkR a2 (mkB a1 t1 a1 t2) a2 (mkB a3 t3 a3 t4)"
| "baliL t1 a t2 = mkB a t1 a t2"

fun baliR :: "'k psrbt \<Rightarrow> 'k\<times>nat \<Rightarrow> 'k psrbt \<Rightarrow> 'k psrbt" 
  where
"baliR t1 a1 (R _ (R _ t2 a2 t3) a3 t4) = mkR a2 (mkB a1 t1 a1 t2) a2 (mkB a3 t3 a3 t4)" |
"baliR t1 a1 (R _ t2 a2 (R _ t3 a3 t4)) = mkR a2 (mkB a1 t1 a1 t2) a2 (mkB a3 t3 a3 t4)" |
"baliR t1 a t2 = mkB a t1 a t2"


fun paint :: "tcolor \<Rightarrow> 'k psrbt \<Rightarrow> 'k psrbt" where
"paint c Leaf = Leaf" |
"paint c (Node l (a, (_,mkp)) r) = Node l (a, (c,mkp)) r"

fun baldL :: "'k psrbt \<Rightarrow> 'k\<times>nat \<Rightarrow> 'k psrbt \<Rightarrow> 'k psrbt" 
  where
"baldL (R _ t1 x t2) y t3 = mkR y (mkB x t1 x t2) y t3" |
"baldL bl x (B _ t1 y t2) = baliR bl x (mkR y t1 y t2)" |
"baldL bl x (R _ (B _ t1 y t2) z t3) 
  = mkR y (mkB x bl x t1) y (baliR t2 z (paint Red t3))" |
"baldL t1 x t2 = mkR x t1 x t2"

fun baldR :: "'k psrbt \<Rightarrow> 'k\<times>nat \<Rightarrow> 'k psrbt \<Rightarrow> 'k psrbt" 
  where
"baldR t1 x (R _ t2 y t3) = mkR x t1 x (mkB y t2 y t3)" |
"baldR (B _ t1 x t2) y t3 = baliL (mkR x t1 x t2) y t3" |
"baldR (R _ t1 x (B _ t2 y t3)) z t4 
  = mkR y (baliL (paint Red t1) x t2) y (mkB z t3 z t4)" |
"baldR t1 x t2 = mkR x t1 x t2"

fun upd :: "'k::linorder \<Rightarrow> nat \<Rightarrow> 'k psrbt \<Rightarrow> 'k psrbt" where
"upd x y Leaf = mkR (x,y) Leaf (x,y) Leaf" |
"upd x y (B _ l (a,b) r) = (case cmp x a of
  LT \<Rightarrow> baliL (upd x y l) (a,b) r |
  GT \<Rightarrow> baliR l (a,b) (upd x y r) |
  EQ \<Rightarrow> mkB (x,y) l (x,y) r) " |
"upd x y (R _ l (a,b) r) = (case cmp x a of
  LT \<Rightarrow> mkR (a,b) (upd x y l) (a,b) r|
  GT \<Rightarrow> mkR (a,b) l (a,b) (upd x y r)|
  EQ \<Rightarrow> mkR (x,y) l (x,y) r) "

definition update :: "'k::linorder \<Rightarrow> nat \<Rightarrow> 'k psrbt \<Rightarrow> 'k psrbt" 
where
"update x y t = paint Black (upd x y t)"

fun update_new :: "'k::linorder \<Rightarrow> nat \<Rightarrow> 'k apst \<Rightarrow> 'k apst" 
where
"update_new x y (t, count) = ((paint Black (upd x y t)), count)"



fun combine :: "'k psrbt \<Rightarrow> 'k psrbt \<Rightarrow> 'k psrbt" 
  where
"combine Leaf t = t" |
"combine t Leaf = t" |
"combine (R _ t1 a t2) (R _ t3 c t4) =
  (case combine t2 t3 of
     R _ u2 b u3 \<Rightarrow> (mkR b (mkR a t1 a u2) b (mkR c u3 c t4)) |
     t23 \<Rightarrow> mkR a t1 a (mkR c t23 c t4))" |
"combine (B _ t1 a t2) (B _ t3 c t4) =
  (case combine t2 t3 of
     R _ t2' b t3' \<Rightarrow> mkR b (mkB a t1 a t2') b (mkB c t3' c t4) |
     t23 \<Rightarrow> baldL t1 a (mkB c t23 c t4))" |
"combine t1 (R _ t2 a t3) = mkR a (combine t1 t2) a t3" |
"combine (R _ t1 a t2) t3 = mkR a t1 a (combine t2 t3)"

fun color :: "'k psrbt \<Rightarrow> tcolor" where
"color Leaf = Black" |
"color (Node _ (_, (c,_)) _) = c"


fun del :: "'k::linorder \<Rightarrow> 'k psrbt \<Rightarrow> 'k psrbt" where
"del x Leaf = Leaf" |
"del x (Node l ((a,b), (c,_)) r) = (case cmp x a of
     LT \<Rightarrow> if l \<noteq> Leaf \<and> color l = Black
           then baldL (del x l) (a,b) r else mkR (a,b) (del x l) (a,b) r|
     GT \<Rightarrow> if r \<noteq> Leaf \<and> color r = Black
           then baldR l (a,b) (del x r) else mkR (a,b) l (a,b) (del x r)|
     EQ \<Rightarrow> combine l r)"

definition delete :: "'k::linorder \<Rightarrow> 'k psrbt \<Rightarrow> 'k psrbt" where
"delete x t = paint Black (del x t)"

fun delete_new :: "'k::linorder \<Rightarrow> 'k apst \<Rightarrow> 'k apst" where
"delete_new x (t, count) = (paint Black (del x t), count)"


fun search :: "'k psrbt \<Rightarrow> 'k::linorder \<Rightarrow> 'k psrbt * bool" where
  "search Leaf x = (Leaf, False)"|
  "search (Node l((a,b), c, (mk, mp)) r) x = (if cmp mk x = EQ
    then (Node l((a,b), c, (mk, Suc mp)) r, True)
    else (case cmp x a of
      EQ \<Rightarrow> (mkNode c (mk, mp) l (a, Suc b) r, True)|
      LT \<Rightarrow> (mkNode c (mk, mp) (fst(search l x)) (a, b) r, (snd(search l x)))|
      GT \<Rightarrow> (mkNode c (mk, mp) l (a, b) (fst(search r x)), (snd(search r x)))))"

value"(1::nat) div 2"

(*fun tree_div ::"'k psrbt \<Rightarrow> nat \<Rightarrow> 'k psrbt" where
  "tree_div Leaf count = Leaf"|
  "tree_div (Node l ((a,b), c, (mk, mp)) r) count = 
  (if cmp count max = EQ
    then (Node (tree_div l count) ((a,b div 2), c, (mk, mp div 2)) (tree_div r count))
    else (Node l ((a,b), c, (mk, mp)) r))"*)

fun tree_div ::"'k psrbt \<Rightarrow> 'k psrbt" where
  "tree_div Leaf = Leaf"|
  "tree_div (Node l ((a,b), c, (mk, mp)) r) = 
  (Node (tree_div l) ((a,b), c, (mk, mp div 2)) (tree_div r))"

fun search_new:: "'k apst \<Rightarrow> 'k::linorder \<Rightarrow> 'k apst" where
  "search_new (Leaf, count) x = (Leaf, Suc count)"|
  "search_new (t, count) x = (if cmp (Suc count) Max = GT
   then (fst(search (tree_div t) x), 0)
   else (fst(search t x), Suc count))"


fun search01 :: "nat psrbt \<Rightarrow> nat \<Rightarrow> nat psrbt * bool" where
  "search01 Leaf x = (Leaf, False)"|
  "search01 (Node l((a,b), c, (mk, mp)) r) x = (if cmp mk x = EQ
    then (Node l((a,b), c, (mk, Suc mp)) r, True)
    else (case cmp x a of
      EQ \<Rightarrow> (mkNode c (mk, mp) l (a, Suc b) r, True)|
      LT \<Rightarrow> (mkNode c (mk, mp) (fst(search01 l x)) (a, b) r, (snd(search01 l x)))|
      GT \<Rightarrow> (mkNode c (mk, mp) l (a, b) (fst(search01 r x)), (snd(search01 r x)))))"


definition "t1 = Node (Node (Node Leaf ((1, 0), Black, (1,0)) Leaf) (((2::nat), (1::nat)), Black, (2::nat,1::nat)) (Node Leaf((3, 1), Black, (3,1)) Leaf))
                       ((4, 0), Black, (7,3))
                       (Node (Node Leaf ((5, 1), Black, (5,1)) Leaf) ((6, 0), Black, (5,3)) (Node Leaf ((7, 1), Black, (7,1)) Leaf))"
value "search01 t1 5"
value "search01 t1 10"

thm search.induct

 term"(B (5, 4) (B (3, 1) (B (1, 0) \<langle>\<rangle> (1, 0) \<langle>\<rangle>) (2, 1) (B (3, 1) \<langle>\<rangle> (3, 1) \<langle>\<rangle>)) (4, 0)
   (B (5, 4) (B (5, 1) \<langle>\<rangle> (5, 1) \<langle>\<rangle>) (6, 0) (B (7, 1) \<langle>\<rangle> (7, 1) \<langle>\<rangle>)), True)"


fun get_kp :: "'k psrbt \<Rightarrow> 'k::linorder \<Rightarrow> nat option" where
  "get_kp Leaf x = None"|
  "get_kp (Node l((a,b), _, (mk, mp)) r) x = (if cmp mk x = EQ
    then Some mp
    else (case cmp x a of
      EQ \<Rightarrow> Some b|
      LT \<Rightarrow> get_kp l x|
      GT \<Rightarrow> get_kp r x))"


fun get_option_value :: "nat option \<Rightarrow> nat" where
  "get_option_value (Some x) = x" |
  "get_option_value None = 0" 

fun suc_list :: "'k::linorder \<Rightarrow> ('k*nat) list \<Rightarrow> ('k*nat) list" where
"suc_list x [] = []"|
"suc_list x ((a,b)#ps) = 
  (if x = a then (x, Suc b)# ps else (a, b)# suc_list x ps)"



subsubsection \<open>Invariants\<close>

fun bheight :: "'k psrbt \<Rightarrow> nat" where
"bheight Leaf = 0" |
"bheight (Node l (x, (c,_)) r) = (if c = Black then bheight l + 1 else bheight l)"

fun invc :: "'k psrbt \<Rightarrow> bool" where
"invc Leaf = True" |
"invc (Node l (a, (c,_)) r) =
  (invc l \<and> invc r \<and> (c = Red \<longrightarrow> color l = Black \<and> color r = Black))"

fun invc2 :: "'k psrbt \<Rightarrow> bool" \<comment> \<open>Weaker version\<close> where
"invc2 Leaf = True" |
"invc2 (Node l (a, _) r) = (invc l \<and> invc r)"

fun invh :: "'k psrbt \<Rightarrow> bool" where
"invh Leaf = True" |
"invh (Node l (x, _) r) = (invh l \<and> invh r \<and> bheight l = bheight r)"

fun inorder2 :: "('a*'c*'b)tree \<Rightarrow> 'b list" where
"inorder2 Leaf = []" |
"inorder2 (Node l (a, _, b) r) = inorder2 l @ b # inorder2 r"

fun preorder2 :: "('a*'c*'a)tree \<Rightarrow> 'a list" where
"preorder2 Leaf = []"|
"preorder2 (Node l (a, _, b) r) = b # a # preorder2 l @ preorder2 r"


fun invpst :: "'k psrbt \<Rightarrow> bool" where
  "invpst Leaf = True"
| "invpst (Node l (x, _, mkp) r) \<longleftrightarrow> invpst l \<and> invpst r
    \<and> is_max2 mkp (set (inorder2 l @ mkp # inorder2 r))"

fun invpst2 :: "'k psrbt \<Rightarrow> bool" where
  "invpst2 Leaf = True"
| "invpst2 (Node l (x, _, mkp) r) \<longleftrightarrow> invpst2 l \<and> invpst2 r
    \<and> is_max3 mkp (set (inorder2 l @ mkp # inorder2 r))"


definition inv_rb_apst :: "'k psrbt \<Rightarrow> bool" where
"inv_rb_apst t = (invc t \<and> invh t \<and> invpst t \<and> color t = Black)"

fun inv_apst_new :: "'k apst \<Rightarrow> bool" where
"inv_apst_new (t, count) = (invc t \<and> invh t \<and> invpst t \<and> color t = Black)"
                     

subsection \<open>Functional Correctness\<close>

lemma inorder_paint[simp]: "inorder(paint c t) = inorder t"
by(cases t) (auto)


lemma inorder_mkNode[simp]:
  "inorder (mkNode c mkp l a r) = inorder l @ a # inorder r"
by (auto simp: mkNode_def)

lemma inorder_baliL[simp]:
  "inorder(baliL l a r) = inorder l @ a # inorder r"
by(cases "(l,a,r)" rule: baliL.cases) (auto)

lemma inorder_baliR[simp]:
  "inorder(baliR l a r) = inorder l @ a # inorder r"
  by(cases "(l,a,r)" rule: baliR.cases) (auto)

lemma inorder_baldL[simp]:
  "inorder(baldL l a r) = inorder l @ a # inorder r"
  apply (cases "(l,a,r)" rule: baldL.cases)
  by auto

lemma inorder_baldR[simp]:
  "inorder(baldR l a r) = inorder l @ a # inorder r"
  apply(cases "(l,a,r)" rule: baldR.cases)
  by auto

lemma inorder_combine[simp]:
  "inorder(combine l r) = inorder l @ inorder r"
by (induction l r rule: combine.induct) (auto split: tree.split tcolor.split)

lemma inorder_upd:
  "sorted1(inorder t) \<Longrightarrow> inorder(upd x y t) = upd_list x y (inorder t)"
  apply(induction x y t rule: upd.induct)
  apply simp
  by(auto simp: upd_list_simps)

theorem  inorder_update:
  "sorted1(inorder t) \<Longrightarrow> inorder(update x y t) = upd_list x y (inorder t)" 
  by (simp add: inorder_upd update_def)

lemma inorder_update_new:
  "sorted1(inorder t) \<Longrightarrow> inorder(fst(update_new x y (t,count))) = upd_list x y (inorder t)" 
  by (simp add: inorder_upd update_def)


lemma inorder_del:
 "sorted1(inorder t) \<Longrightarrow>  inorder(del x t) = del_list x (inorder t)"
by(induction x t rule: del.induct)
  (auto simp: del_list_simps)

theorem  inorder_delete:
  "sorted1(inorder t) \<Longrightarrow> inorder(delete x t) = del_list x (inorder t)"
  by(simp add: delete_def inorder_del)

theorem  inorder_delete_new:
  "sorted1(inorder t) \<Longrightarrow> inorder(fst (delete_new x (t,count))) = del_list x (inorder t)"
  by(simp add: delete_def inorder_del)


theorem inorder_search:
  "sorted1(inorder t) \<Longrightarrow> map fst(inorder(fst(search t x))) = map fst (inorder t)"
  apply(induction t x rule: search.induct)
   apply(simp add:mkNode_def)+
  using sorted_cons sorted_wrt_append by blast


theorem inorder_div: 
   "sorted1(inorder t) \<Longrightarrow> inorder (tree_div t) = inorder t"
proof (induction t)
  case Leaf show ?case by simp
next
  case (Node l x r)
  obtain a b c mk mp where x_def: "x = ((a, b), c, (mk, mp))" 
    by (cases x) auto
  from Node.prems have 
    sorted_t: "sorted (map fst (inorder l @ (a, b) # inorder r))"
    by (simp add: x_def )
  have sorted_l: "sorted1 (inorder l)"
    using sorted_t sorted_wrt_append by auto
  have sorted_r: "sorted1 (inorder r)"
    using sorted_mid_iff sorted_t by force
  have IH_l: "inorder (tree_div l) = inorder l" 
    using Node.IH(1) sorted_l .
  have IH_r: "inorder (tree_div r) = inorder r" 
    using Node.IH(2) sorted_r .
  show ?case by (simp add: x_def IH_l IH_r)
qed
theorem inorder_search_new:
  "sorted1(inorder t) \<Longrightarrow> 
   map fst(inorder(fst(search_new (t, count) x))) = map fst (inorder t)"
  apply(induction t x rule: search.induct)
   apply(simp add:mkNode_def)+
  by (simp add: inorder_div inorder_search sorted_wrt_append)



subsection \<open>Invariant Preservation\<close>


lemma color_paint_Black: "color (paint Black t) = Black"
  by (cases t) auto

theorem rb_apst_Leaf: "inv_rb_apst Leaf"
by (simp add: inv_rb_apst_def)

lemma invc2I: "invc t \<Longrightarrow> invc2 t"
by (cases t rule: invc.cases) simp+

lemma paint_invc2: "invc2 t \<Longrightarrow> invc2 (paint c t)"
by (cases t) auto

lemma invc_paint_Black: "invc2 t \<Longrightarrow> invc (paint Black t)"
by (cases t) auto

lemma invh_paint: "invh t \<Longrightarrow> invh (paint c t)"
by (cases t) auto

lemma invc_mkRB[simp]:
  "invc (mkR mkp l a r) \<longleftrightarrow> invc l \<and> invc r \<and> color l = Black \<and> color r = Black"
  "invc (mkB mkp l a r) \<longleftrightarrow> invc l \<and> invc r"
by (simp_all add: mkNode_def)

lemma color_mkNode[simp]: "color (mkNode c l a r mkp) = c"
by (simp_all add: mkNode_def)


subsubsection \<open>Update\<close>

lemma invc_baliL:
  "\<lbrakk>invc2 l; invc r\<rbrakk> \<Longrightarrow> invc (baliL l a r)"
by (induct l a r rule: baliL.induct) auto

lemma invc_baliR:
  "\<lbrakk>invc l; invc2 r\<rbrakk> \<Longrightarrow> invc (baliR l a r)"
by (induct l a r rule: baliR.induct) auto

lemma bheight_mkRB[simp]:
  "bheight (mkR mkp l a r) = bheight l"
  "bheight (mkB mkp l a r) = Suc (bheight l)"
  by (simp_all add: mkNode_def)

lemma bheight_baliL:
  "bheight l = bheight r \<Longrightarrow> bheight (baliL l a r) = Suc (bheight l)"
by (induct l a r rule: baliL.induct) auto

lemma bheight_baliR:
  "bheight l = bheight r \<Longrightarrow> bheight (baliR l a r) = Suc (bheight l)"
by (induct l a r rule: baliR.induct) auto

lemma invh_mkNode[simp]:
  "invh (mkNode c mkp l a r) \<longleftrightarrow> invh l \<and> invh r \<and> bheight l = bheight r"
by (simp add: mkNode_def)

lemma invh_baliL:
  "\<lbrakk> invh l; invh r; bheight l = bheight r \<rbrakk> \<Longrightarrow> invh (baliL l a r)"
by (induct l a r rule: baliL.induct) auto

lemma invh_baliR:
  "\<lbrakk> invh l; invh r; bheight l = bheight r \<rbrakk> \<Longrightarrow> invh (baliR l a r)"
by (induct l a r rule: baliR.induct) auto

lemma invc_upd: assumes "invc t"
  shows "color t = Black \<Longrightarrow> invc (upd x y t)" "invc2 (upd x y t)"
using assms
apply (induct x y t rule: upd.induct) 
   by(auto simp: invc_baliL invc_baliR invc2I mkNode_def)

lemma invh_upd: assumes "invh t"
  shows "invh (upd x y t)" "bheight (upd x y t) = bheight t"
using assms
apply(induct x y t rule: upd.induct)
  by(auto simp: invh_baliL invh_baliR bheight_baliL bheight_baliR)

lemma invpst_paint[simp]: "invpst (paint c t) = invpst t"
by (cases "(c,t)" rule: paint.cases) auto

lemma is_max2_Empty[simp]: "\<not>is_max2 x {}"
by (auto simp: is_max2_def)

lemma is_max2_singleton[simp]: "is_max2 a {b} \<longleftrightarrow> b=a"
by (auto simp: is_max2_def)

lemma is_max2_insert:
  "is_max2 x (insert y ys) 
  \<longleftrightarrow> (y=x \<and> (\<forall>z\<in>ys. snd x \<ge> snd z)) \<or> (snd x \<ge> snd y \<and> is_max2 x ys)"
by (auto simp: is_max2_def)

lemma is_max2_union:
  "is_max2 x (ys \<union> zs) 
  \<longleftrightarrow> (is_max2 x ys \<and> (\<forall>z\<in>zs. snd x \<ge> snd z)) 
    \<or> ((\<forall>y\<in>ys. snd x \<ge> snd y) \<and> is_max2 x zs)"
by (auto simp: is_max2_def)

lemma is_max2_max2_insI: "is_max2 y ys \<Longrightarrow> is_max2 (max2 x y) (insert x ys)"
  by (auto simp: is_max2_def max2_def split: prod.split)

lemma is_max2_mergeI: 
  "is_max2 x xs \<Longrightarrow> is_max2 y ys \<Longrightarrow> is_max2 (max2 x y) (xs \<union> ys)"
by (auto simp: is_max2_def max2_def split: prod.split)

thm  prod.split
lemma is_max2_max2_insI2: "is_max2 y ys \<Longrightarrow>
   is_max2(max2 x (max2 z y)) (insert (max2 x (max2 z y)) ys)"
  by (auto simp: is_max2_def max2_def split: prod.split)


lemma is_max2_max2_insI3: "is_max2 x xs \<Longrightarrow> is_max2 y ys \<Longrightarrow>
  is_max2 (max2 a (max2 b (max2 x y))) (insert x (insert (max2 a (max2 b (max2 x y))) (insert y (xs \<union> ys))))"
  by (auto simp: is_max2_def max2_def split: prod.split)


theorem invpst_mkNode[simp]: "invpst (mkNode c mkp l a r) \<longleftrightarrow> invpst l \<and> invpst r"
  apply (cases l rule: invpst.cases; 
       cases r rule: invpst.cases; 
       simp add: mkNode_def max_kp_def)
  subgoal using is_max2_max2_insI2 by blast
  subgoal apply (auto intro!: is_max2_max2_insI2  simp: insert_commute)
    by (metis (no_types, lifting) insert_commute is_max2_max2_insI2)
  subgoal
    by (smt (verit) Un_insert_left Un_insert_right insert_commute is_max2_max2_insI3 sup.idem sup_assoc)
  done


lemma invpst_baliR: "invpst l \<Longrightarrow> invpst r \<Longrightarrow> invpst (baliR l a r)"
  apply (cases "(l,a,r)" rule: baliR.cases)
  by auto


lemma invpst_baliL: "invpst l \<Longrightarrow> invpst r \<Longrightarrow> invpst (baliL l a r)"
  apply (cases "(l,a,r)" rule: baliL.cases) 
by auto

lemma invpst_upd: "invpst t \<Longrightarrow> invpst (upd x y t)"
by (induct x y t rule: upd.induct) (auto simp: invpst_baliR invpst_baliL)

theorem rb_apst_update: "inv_rb_apst t \<Longrightarrow> inv_rb_apst (update x y t)"
by (simp add: invc_upd(2) invh_upd(1) color_paint_Black invc_paint_Black 
  invh_paint inv_rb_apst_def update_def invpst_upd)


theorem rb_apst_update_new: 
  "inv_apst_new t \<Longrightarrow> inv_apst_new (update_new x y t)"
proof -
  assume inv_t: "inv_apst_new t"
  obtain k ps where t_def: "t = (k, ps)"
    by (cases t)
  from inv_t[unfolded  t_def] have inv_props:
    "invpst k"
    "invh k"
    "invc k" 
    "color k = Black"
    by auto

  let ?t' = "update_new x y t"
  obtain k' ps' where t'_def: "?t' = (k', ps')"
    by (cases ?t')

  have "invpst k'"
    using inv_props(1) invpst_upd t'_def t_def by fastforce
    
  moreover have "invh k'"
    by (metis Pair_inject inv_props(2) invh_paint invh_upd(1) t'_def t_def update_new.simps)
  moreover have "invc k'"
    using inv_props(3) invc_paint_Black invc_upd(2) t'_def t_def by fastforce

  moreover have "color k' = Black"
    using color_paint_Black t'_def t_def by fastforce

  ultimately show ?thesis
    by (simp add: t'_def)
qed

theorem rb_apst_update_new2: "inv_apst_new t \<Longrightarrow> inv_apst_new (update_new x y t)"
  by (smt (verit, best) Pair_inject color_paint_Black inv_apst_new.elims(1) invc_paint_Black
  invc_upd(2) invh_paint invh_upd(1) invpst_paint invpst_upd update_new.elims)


subsubsection \<open>Delete\<close>

lemma bheight_paint_Red:
  "color t = Black \<Longrightarrow> bheight (paint Red t) = bheight t - 1"
  by (cases t) auto

lemma invh_baldL_invc:
  "\<lbrakk> invh l;  invh r;  bheight l + 1 = bheight r;  invc r \<rbrakk>
   \<Longrightarrow> invh (baldL l a r) \<and> bheight (baldL l a r) = bheight l + 1"
by (induct l a r rule: baldL.induct)
   (auto simp: invh_baliR invh_paint bheight_baliR bheight_paint_Red)

lemma invh_baldL_Black:
  "\<lbrakk> invh l;  invh r;  bheight l + 1 = bheight r;  color r = Black \<rbrakk>
   \<Longrightarrow> invh (baldL l a r) \<and> bheight (baldL l a r) = bheight r"
by (induct l a r rule: baldL.induct) (auto simp add: invh_baliR bheight_baliR)

lemma invc_baldL: "\<lbrakk>invc2 l; invc r; color r = Black\<rbrakk> \<Longrightarrow> invc (baldL l a r)"
by (induct l a r rule: baldL.induct) (auto simp: invc_baliR invc2I mkNode_def)

lemma invc2_baldL: "\<lbrakk> invc2 l; invc r \<rbrakk> \<Longrightarrow> invc2 (baldL l a r)"
by (induct l a r rule: baldL.induct) 
   (auto simp: invc_baliR paint_invc2 invc2I mkNode_def)

lemma invh_baldR_invc:
  "\<lbrakk> invh l;  invh r;  bheight l = bheight r + 1;  invc l \<rbrakk>
  \<Longrightarrow> invh (baldR l a r) \<and> bheight (baldR l a r) = bheight l"
by(induct l a r rule: baldR.induct)
  (auto simp: invh_baliL bheight_baliL invh_paint bheight_paint_Red)

lemma invc_baldR: "\<lbrakk>invc a; invc2 b; color a = Black\<rbrakk> \<Longrightarrow> invc (baldR a x b)"
by (induct a x b rule: baldR.induct) (simp_all add: invc_baliL mkNode_def)

lemma invc2_baldR: "\<lbrakk> invc l; invc2 r \<rbrakk> \<Longrightarrow>invc2 (baldR l x r)"
by (induct l x r rule: baldR.induct) 
   (auto simp: invc_baliL paint_invc2 invc2I mkNode_def)

lemma invh_combine:
  "\<lbrakk> invh l; invh r; bheight l = bheight r \<rbrakk>
  \<Longrightarrow> invh (combine l r) \<and> bheight (combine l r) = bheight l"
by (induct l r rule: combine.induct)
   (auto simp: invh_baldL_Black split: tree.splits tcolor.splits)

lemma invc_combine:
  assumes "invc l" "invc r"
  shows "color l = Black \<Longrightarrow> color r = Black \<Longrightarrow> invc (combine l r)"
         "invc2 (combine l r)"
using assms
by (induct l r rule: combine.induct)
   (auto simp: invc_baldL invc2I mkNode_def split: tree.splits tcolor.splits)

lemma neq_LeafD: "t \<noteq> Leaf \<Longrightarrow> \<exists>l x c r. t = Node l (x,c) r"
by(cases t) auto

lemma del_invc_invh: "invh t \<Longrightarrow> invc t \<Longrightarrow> invh (del x t) \<and>
   (color t = Red \<and> bheight (del x t) = bheight t \<and> invc (del x t) \<or>
    color t = Black \<and> bheight (del x t) = bheight t - 1 \<and> invc2 (del x t))"
proof (induct x t rule: del.induct)
case (2 x _ y _ c)
  have "x = y \<or> x < y \<or> x > y" by auto
  thus ?case proof (elim disjE)
    assume "x = y"
    with 2 show ?thesis
    by (cases c) (simp_all add: invh_combine invc_combine)
  next
    assume "x < y"
    with 2 show ?thesis
      by(cases c)
        (auto 
          simp: invh_baldL_invc invc_baldL invc2_baldL mkNode_def 
          dest: neq_LeafD)
  next
    assume "y < x"
    with 2 show ?thesis
      by(cases c)
        (auto 
          simp: invh_baldR_invc invc_baldR invc2_baldR mkNode_def 
          dest: neq_LeafD)
  qed
qed auto

lemma invpst_baldR: "invpst l \<Longrightarrow> invpst r \<Longrightarrow> invpst (baldR l a r)"
  apply (cases "(l,a,r)" rule: baldR.cases) 
  by(auto simp: invpst_baliL)

lemma invpst_baldL: "invpst l \<Longrightarrow> invpst r \<Longrightarrow> invpst (baldL l a r)"
by (cases "(l,a,r)" rule: baldL.cases) (auto simp: invpst_baliR)

lemma invpst_combine: "invpst l \<Longrightarrow> invpst r \<Longrightarrow> invpst (combine l r)"
by(induction l r rule: combine.induct)
  (auto split: tree.splits tcolor.splits simp: invpst_baldR invpst_baldL)

lemma invpst_del: "invpst t \<Longrightarrow> invpst (del x t)"
  apply(induct x t rule: del.induct)
   apply simp
  apply(simp split:tree.splits)
  by(auto simp: invpst_baldR invpst_baldL invpst_combine)

theorem rb_apst_delete: "inv_rb_apst t \<Longrightarrow> inv_rb_apst (delete k t)"
apply (clarsimp simp: delete_def inv_rb_apst_def)
apply (frule (1) del_invc_invh[where x=k])
apply (auto simp: invc_paint_Black invh_paint color_paint_Black invpst_del)
done

theorem rb_apst_delete_new: "inv_apst_new t \<Longrightarrow> inv_apst_new (delete_new k t)"
  by (metis color_paint_Black delete_def delete_new.simps inv_apst_new.elims(2) 
      inv_apst_new.simps inv_rb_apst_def rb_apst_delete)



subsubsection \<open>Search\<close>


fun pst_getmax where
"pst_getmax (Node l(_, _, a) r) = a"

fun set_tree2 :: "('a*'c*'b) tree \<Rightarrow> 'b set" where
"set_tree2 Leaf = {}" |
"set_tree2 (Node l (_, _, a) r) = {a} \<union> set_tree2 l \<union> set_tree2 r"

lemma finite_set_tree2[simp]: "finite(set_tree2 t)"
  by(induction t) auto

lemma eq_set_tree_empty2[simp]: "set_tree2 t = {} \<longleftrightarrow> t = Leaf"
by (cases t) auto

lemma set_inorder2[simp]: "set (inorder2 t) = set_tree2 t"
by (induction t) auto

lemma length_inorder2[simp]: "length (inorder2 t) = size t"
by (induction t) auto

lemma pst_getmax_ismax: 
  "invpst t \<Longrightarrow> t\<noteq>Leaf \<Longrightarrow> is_max2 (pst_getmax t) (set_tree2 t)"
  apply (cases t rule: pst_getmax.cases)
  by auto

lemma rb_apst_getmax_ismax: 
  "inv_rb_apst t \<Longrightarrow> t\<noteq>Leaf \<Longrightarrow> is_max2 (pst_getmax t) (set_tree2 t)"
unfolding inv_rb_apst_def by (simp add: pst_getmax_ismax)

lemma pst_max_noLeaf: "invpst t \<Longrightarrow> t\<noteq>Leaf \<Longrightarrow> mp\<ge> snd(pst_getmax t) \<Longrightarrow> \<forall>y\<in>set_tree2 t. snd y \<le> mp"
  by (meson dual_order.trans is_max2_def pst_getmax_ismax)

lemma pst_max_Leaf[simp]:"t = Leaf \<Longrightarrow> \<forall>y\<in>set_tree2 t. snd y \<le> mp"
  by simp


lemma pst_max: "invpst t \<Longrightarrow>  mp\<ge> snd(pst_getmax t) \<Longrightarrow> \<forall>y\<in>set_tree2 t. snd y \<le> mp"
  by (metis empty_iff pst_max_noLeaf set_tree2.simps(1))

(*
fun set_tree3 :: "('a*'c*'a) tree \<Rightarrow> 'a set" where
"set_tree3 Leaf = {}" |
"set_tree3 (Node l (a, _, b) r) = {b} \<union> {a} \<union> set_tree3 l \<union> set_tree3 r"

lemma finite_set_tree3[simp]: "finite(set_tree3 t)"
  by(induction t) auto

lemma eq_set_tree_empty3[simp]: "set_tree3 t = {} \<longleftrightarrow> t = Leaf"
by (cases t) auto

lemma set_preorder2[simp]: "set (preorder2 t) = set_tree3 t"
by (induction t) auto

lemma length_preorder2[simp]: "length (preorder2 t) = 2 * size t"
by (induction t) auto
*)

definition "rbt_is_empty t \<equiv> t = Leaf"

lemma rbt_is_empty: "rbt_is_empty t \<longleftrightarrow> inorder t = []"
by (cases t) (auto simp: rbt_is_empty_def)

definition empty where "empty = Leaf"


lemma max_union: "is_max2(mk, mp) (insert (mk, mp) set1) \<Longrightarrow> 
                  is_max2(mk, Suc mp) (insert (mk, Suc mp) set1)"
  apply(simp add:is_max2_def)
  by auto

thm tree.splits
lemma invpst_search: "invpst t \<Longrightarrow> invpst (fst(search t x))"
  apply(induction t x rule:search.induct)
    apply simp
  apply(simp split:tree.splits)
  by (meson max_union)

 

lemmas tree2_induct = tree.induct[where 'a = "(('k \<times>'n) \<times> ('c \<times> ('k \<times> 'n)))", split_format(complete)]


lemma bhight_search:"bheight t = bheight (fst(search t x))"
  apply (induct t x rule:search.induct) 
   apply auto
  by (metis bheight_mkRB(1) tcolor.exhaust)+


lemma invh_bheight: "invh t \<Longrightarrow> invh (fst(search t x))"
  apply(induction t x rule:search.induct)
    apply simp
   apply(simp split:tree.splits)
   apply auto
     apply (simp add: bhight_search)
  by (metis bhight_search)


lemma color_search:"color t = Black \<Longrightarrow> color (fst(search t x)) = Black"
  by (induct t x rule:search.induct) auto


lemma invc_search : "invc t \<Longrightarrow> invc (fst(search t x))"
proof (induct t rule:tree2_induct)
  case Leaf
  then show ?case 
    by simp
next               
  case (Node x1 a b a a b x3)
  then show ?case  
    apply(induct)
    apply (auto split:if_splits prod.split)
    apply (metis invc_mkRB(2) tcolor.exhaust)
    apply (metis invc_mkRB(2) tcolor.exhaust)
    by (simp add: color_search mkNode_def)+
qed

theorem rb_apst_search: "inv_rb_apst t \<Longrightarrow> inv_rb_apst (fst(search t x))"

  apply(simp add:inv_rb_apst_def)

  by (simp add: invpst_search invc_search invh_bheight color_search)


lemma bheight_preserved: "bheight (tree_div t) = bheight t"
proof (induction t)
  case Leaf
  then show ?case by simp
next
  case (Node l x r)
  obtain a b c mk mp where x_def: "x = ((a, b), c, (mk, mp))"
    by (metis prod.exhaust_sel)
  
  have "bheight (tree_div l) = bheight l" using Node.IH(1) .
  moreover have "bheight (tree_div r) = bheight r" using Node.IH(2) .
  ultimately show ?case
    by (auto simp: x_def)
qed


lemma div_invh: "invh t \<Longrightarrow> invh (tree_div t)"
proof (induction t)
  case Leaf
  then show ?case by simp
next
  case (Node l x r)
  obtain a b c mk mp where x_def: "x = ((a, b), c, (mk, mp))"
    by (metis old.prod.exhaust)

  from Node.prems have inv_props:
    "invh l"
    "invh r"
    "bheight l = bheight r"
    by (auto simp: x_def)
  
  have IH_l: "invh (tree_div l)" using Node.IH(1) inv_props(1) .
  have IH_r: "invh (tree_div r)" using Node.IH(2) inv_props(2) .
  
  moreover have "bheight (tree_div l) = bheight l"
    using inv_props(1) by (simp add: bheight_preserved)
  moreover have "bheight (tree_div r) = bheight r"
    using inv_props(2) by (simp add: bheight_preserved)
  ultimately have "bheight (tree_div l) = bheight (tree_div r)"
    using inv_props(3) by simp
  
  then show ?case using IH_l IH_r
    by (auto simp: x_def)
qed

lemma tree_div_color: "color (tree_div t) = color t"
  by (induct t) (auto)

lemma color_div:"color t = Black \<Longrightarrow> color (tree_div t) = Black"
  by (induct t rule:tree_div.induct) auto


lemma invc_div : "invc t \<Longrightarrow> invc (tree_div t)"
proof (induct t rule:tree2_induct)
  case Leaf
  then show ?case 
    by simp
next               
  case (Node x1 a b a a b x3)
  then show ?case  
    apply(induct)
    apply (auto split:if_splits prod.split)
    using color_div apply auto[1]
    using color_div by blast
qed

lemma max_union2: "is_max2(mk, mp) (insert (mk, mp) set1) \<Longrightarrow> 
                  is_max2(mk, Suc mp) (insert (mk, Suc mp) set1)"
  apply(simp add:is_max2_def)
  by auto



lemma inorder2_div_mapping:
  assumes "invpst t"
  shows "set (inorder2 (tree_div t)) = (\<lambda>(k,p). (k, p div 2)) ` set (inorder2 t)"
  using assms
proof (induction t)
  case Leaf
  show ?case by simp
next
  case (Node l x r)
  obtain a b c mk mp where x_def: "x = ((a, b), c, (mk, mp))"
    by (cases x) auto
  
  from Node.prems have inv:
    "invpst l"
    "invpst r"
    by (auto simp: x_def)
  
  have IHl: "set (inorder2 (tree_div l)) = (\<lambda>(k, p). (k, p div 2)) ` set (inorder2 l)"
    using Node.IH(1) inv(1) .
  have IHr: "set (inorder2 (tree_div r)) = (\<lambda>(k, p). (k, p div 2)) ` set (inorder2 r)"
    using Node.IH(2) inv(2) .
  
  have orig_set: "set (inorder2 (Node l x r)) = 
                 set (inorder2 l) \<union> {(mk, mp)} \<union> set (inorder2 r)"
    by (simp add: x_def)
  
  have div_set: "set (inorder2 (tree_div (Node l x r))) = 
                set (inorder2 (tree_div l)) \<union> {(mk, mp div 2)} \<union> set (inorder2 (tree_div r))"
    by (simp add: x_def)
  
  also have "... = (\<lambda>(k, p). (k, p div 2)) ` set (inorder2 l) 
                   \<union> {(mk, mp div 2)} 
                   \<union> (\<lambda>(k, p). (k, p div 2)) ` set (inorder2 r)"
    using IHl IHr by auto
  
  also have "... = (\<lambda>(k, p). (k, p div 2)) ` (set (inorder2 l) \<union> {(mk, mp)} \<union> set (inorder2 r))"
    by (auto simp: image_Un)
  
  finally show ?case 
    using orig_set by presburger
qed


lemma invpst_div: "invpst t \<Longrightarrow> invpst (tree_div t)"
proof (induction t)
  case Leaf
  show ?case by simp
next
  case (Node l x r)
  obtain a b c mk mp where x_def: "x = ((a, b), c, (mk, mp))"
    by (cases x) auto
  
  from Node.prems have inv:
    "invpst l"
    "invpst r"
    "is_max2 (mk, mp) (set (inorder2 l @ (mk, mp) # inorder2 r))"
    by (auto simp: x_def)
  
  from Node.IH(1) inv(1) have inv_l: "invpst (tree_div l)" .
  from Node.IH(2) inv(2) have inv_r: "invpst (tree_div r)" .
  
  let ?S = "set (inorder2 l) \<union> {(mk, mp)} \<union> set (inorder2 r)"
  let ?S_div = "(\<lambda>(k,p). (k, p div 2)) ` ?S"
  
  have set_eq: "set (inorder2 (tree_div l) @ (mk, mp div 2) # inorder2 (tree_div r)) = ?S_div"
    using inorder2_div_mapping[OF inv(1)] inorder2_div_mapping[OF inv(2)]
    by (auto simp: x_def image_Un)
  
  have "is_max2 (mk, mp div 2) ?S_div"
    unfolding is_max2_def
  proof (intro conjI ballI)
    show "(mk, mp div 2) \<in> ?S_div" by auto
    
    fix y
    assume "y \<in> ?S_div"
    then obtain k p where y: "y = (k, p div 2)" and orig: "(k, p) \<in> ?S"
      by auto
    
    from inv(3) orig have "p \<le> mp"
      by (metis Node.prems Orderings.order_eq_iff is_max2_insert mk_disjoint_insert pst_getmax.simps pst_getmax_ismax set_inorder2 set_tree2.simps(2) snd_conv sup_commute tree.discI x_def)
    
    then show "snd y \<le> snd (mk, mp div 2)"
      using div_le_mono by (auto simp: y)
  qed
  
  with inv_l inv_r set_eq show ?case
    by (auto simp: x_def)
qed






(*lemma invpst_div: "invpst t \<Longrightarrow> invpst (tree_div t)"
proof (induction t)
  case Leaf
  show ?case by simp
next
  case (Node l x r)
  obtain a b c mk mp where x_def: "x = ((a, b), c, (mk, mp))"
    by (cases x) auto
  
  from Node.prems have inv:
    "invpst l"
    "invpst r"
    "is_max2 (mk, mp) (set (inorder2 l @ (mk, mp) # inorder2 r))"
    by (auto simp: x_def)
  
  from Node.IH(1) inv(1) have inv_l: "invpst (tree_div l)" .
  from Node.IH(2) inv(2) have inv_r: "invpst (tree_div r)" .
  
  have "is_max2 (mk, mp div 2) 
          (set (inorder2 (tree_div l) @ (mk, mp div 2) # inorder2 (tree_div r)))"
    unfolding is_max2_def
  proof (intro conjI ballI)
    show "(mk, mp div 2) \<in> set (inorder2 (tree_div l) @ (mk, mp div 2) # inorder2 (tree_div r))"
      by auto
    
    fix y
    assume y_in: "y \<in> set (inorder2 (tree_div l) @ (mk, mp div 2) # inorder2 (tree_div r))"
    
    have "snd y \<le> mp div 2"
    proof (cases "y = (mk, mp div 2)")
      case True
      then show ?thesis by simp
    next
      case False
      then have "y \<in> set (inorder2 (tree_div l)) \<or> y \<in> set (inorder2 (tree_div r))"
        using y_in by auto
      
      moreover {
        assume "y \<in> set (inorder2 (tree_div l))"
        then have "snd y \<le> snd (pst_getmax (tree_div l))"
          using inv_l pst_max by auto
        also have "snd (pst_getmax (tree_div l)) \<le> mp div 2"
        proof -
          have "snd (pst_getmax l) \<le> mp"
            by (metis Un_iff \<open>y \<in> set (aaps_rbt.inorder2 (tree_div l))\<close> aaps_rbt.inorder2.simps(1) empty_iff empty_set inv(1) inv(3) is_max2_def pst_getmax_ismax set_append set_inorder2 snd_conv tree_div.simps(1))
          then show ?thesis
            by (smt (verit, best) \<open>y \<in> set (aaps_rbt.inorder2 (tree_div l))\<close> aaps_rbt.inorder2.simps(1) append_is_Nil_conv div_le_mono in_set_conv_decomp_first pst_getmax.simps snd_conv tree_div.elims)
        qed
        finally have "snd y \<le> mp div 2" .
      }
      moreover {
        assume "y \<in> set (inorder2 (tree_div r))"
        then have "snd y \<le> snd (pst_getmax (tree_div r))"
          using inv_r pst_max by auto
        also have "snd (pst_getmax (tree_div r)) \<le> mp div 2"
        proof -
          have "snd (pst_getmax r) \<le> mp"
            by (metis Un_iff \<open>y \<in> set (aaps_rbt.inorder2 (tree_div r))\<close> aaps_rbt.inorder2.simps(1) aaps_rbt.inorder2.simps(2) empty_iff empty_set inv(2) inv(3) is_max2_def pst_getmax_ismax set_inorder2 set_tree2.simps(2) snd_eqD tree_div.simps(1))
          then show ?thesis
            by (smt (verit, ccfv_threshold) \<open>y \<in> set (aaps_rbt.inorder2 (tree_div r))\<close> aaps_rbt.inorder2.simps(1) div_le_mono list.distinct(1) list.set_cases pst_getmax.simps snd_conv tree_div.elims)
        qed
        finally have "snd y \<le> mp div 2" .
      }
      ultimately show ?thesis by blast
    qed    
  qed
  
  with inv_l inv_r show ?case
    by (auto simp: x_def)
qed*)


theorem rb_apst_div:"inv_rb_apst t \<Longrightarrow> inv_rb_apst (tree_div t)"

  apply(simp add:inv_rb_apst_def)

  by (simp add: invpst_div invc_div div_invh tree_div_color)



theorem rb_apst_search_new: 
  "inv_apst_new t \<Longrightarrow> inv_apst_new (search_new t x)"
proof (cases t)
  case (Pair t_tree count_orig)
  assume inv_t: "inv_apst_new t"
  hence inv_props:
    "invc t_tree"
    "invh t_tree"
    "invpst t_tree"
    "color t_tree = Black"
    by (simp add: Pair)+
  show ?thesis
  proof (cases t_tree)
    case Leaf
    then show ?thesis
      by (simp add: Pair)
  next
    case (Node l a r)
    let ?count' = "Suc count_orig"
    show ?thesis
    proof (cases "cmp ?count' Max = GT")
      case True
      have "search_new t x = (fst (search (tree_div t_tree) x), 0)"
        using Pair Node True by simp
      moreover have "invc (tree_div t_tree)"
        by (simp add: inv_props(1) invc_div)
      moreover have "invh (tree_div t_tree)"
        using div_invh inv_props(2) by auto
      moreover have "invpst (tree_div t_tree)"
        by (simp add: inv_props(3) invpst_div)
      moreover have "color (tree_div t_tree) = Black"
        using inv_props(4) by (cases t_tree) auto
      ultimately show ?thesis
        by (simp add: color_search invc_search invh_bheight invpst_search)
    next
      case False
      hence "search_new t x = (fst (search t_tree x), ?count')"
        using Pair Node by simp
      moreover have "invc (fst (search t_tree x))"
        by (simp add: inv_props(1) invc_search)
      moreover have "invh (fst (search t_tree x))"
        using inv_props(2) invh_bheight by blast
      moreover have "invpst (fst (search t_tree x))"
        by (simp add: inv_props(3) invpst_search)
      moreover have "color (fst (search t_tree x)) = Black"
        using inv_props(4) by (cases t_tree) auto
      ultimately show ?thesis
         by auto
    qed
  qed
qed

                                  

(******************************)

lemma mkNode_Node: "invpst l \<Longrightarrow> invpst r \<Longrightarrow> \<forall>y\<in>set_tree2 l \<union> set_tree2 r. snd y \<le> mp \<Longrightarrow> mp \<ge> b 
                    \<Longrightarrow> max_kp (mk, mp) (a, b) l r = (mk, mp)"
  apply(induct l rule:tree2_induct)
   apply(induct r rule:tree2_induct)
    apply (simp add:max2_def max_kp_def)
   apply (simp add:max2_def max_kp_def)
  apply(induct r rule:tree2_induct)
  by (simp add:max2_def max_kp_def)+
  
lemma mkNode_Node2: "invpst l \<Longrightarrow> invpst r \<Longrightarrow> \<forall>y\<in>set_tree2 l \<union> set_tree2 r. snd y \<le> mp \<Longrightarrow> mp < b 
                    \<Longrightarrow> max_kp (mk, mp) (a, b) l r = (a, b)"
  apply(induct l rule:tree2_induct)
   apply(induct r rule:tree2_induct)
    apply (simp add:max2_def max_kp_def)
  apply (simp add:max2_def max_kp_def)
  apply(induct r rule:tree2_induct)
  by (simp add:max2_def max_kp_def)+

lemma mkNode_Node3: "invpst l \<Longrightarrow> invpst r \<Longrightarrow> \<forall>y\<in>set_tree2 l \<union> set_tree2 r. snd y \<le> mp
                    \<Longrightarrow> mk \<noteq> a \<Longrightarrow> get_option_value(get_kp (mkNode c (mk, mp) l (a, b) r) a) = b"
  apply(cases"mp < b")
   apply(simp add:mkNode_def)
   apply(simp add:mkNode_Node2)
  apply(simp add:not_less mkNode_def)
  by(simp add:mkNode_Node)

lemma get_kp_lt: "invpst l \<Longrightarrow> invpst r \<Longrightarrow> \<forall>y\<in>set_tree2 l \<union> set_tree2 r. snd y \<le> mp \<Longrightarrow> 
                 mk\<noteq>x \<Longrightarrow> x<a \<Longrightarrow> get_kp (mkNode c (mk, mp) l (a, b) r) x = get_kp l x "
  apply(cases"mp < b")
  apply(simp add:mkNode_def)
   apply(simp add:mkNode_Node2)
   apply auto[1]
  apply(simp add:not_less mkNode_def)
  by(simp add:mkNode_Node)

lemma get_kp_rt: "invpst l \<Longrightarrow> invpst r \<Longrightarrow> \<forall>y\<in>set_tree2 l \<union> set_tree2 r. snd y \<le> mp \<Longrightarrow> 
                 mk\<noteq>x \<Longrightarrow> x>a \<Longrightarrow> get_kp (mkNode c (mk, mp) l (a, b) r) x = get_kp r x "
  apply(cases"mp < b")
  apply(simp add:mkNode_def)
   apply(simp add:mkNode_Node2)
   apply auto[1]
  apply(simp add:not_less mkNode_def)
  by(simp add:mkNode_Node)


lemma search_priority_list: "snd(search t x) \<Longrightarrow> sorted1(inorder t) \<Longrightarrow> invpst2 t \<Longrightarrow>
                        get_option_value(map_of (preorder2 (fst(search t x))) x) = Suc (get_option_value(map_of (preorder2 t) x))"
  apply(induction t x rule:search.induct)
  apply simp
  apply(auto simp:  split:option.split if_splits)
  by(auto simp add:mkNode_def is_max3_def)


lemma max2_th:"mp \<ge> b \<Longrightarrow> max2 (mk, mp) (a, b) = (mk, mp)"
  by (simp add:max2_def)

lemma max2_2:"p\<ge>b \<Longrightarrow> p\<ge>(snd kpr) \<Longrightarrow>  max2 (k, p)(max2 kpr (a, b)) = (k, p)"
  apply(simp add:max2_def)
  by (simp add: split_beta)

lemma r_lt:"\<forall>y\<in>set_tree2 r. snd y \<le> mp \<Longrightarrow> r = \<langle>x, (xa, xba, kpr), xc\<rangle> \<Longrightarrow> mp\<ge>(snd kpr)"
  by simp

thm max2_def


(**********left***********)

lemma pst_max2: "l\<noteq>Leaf \<Longrightarrow> invpst l \<Longrightarrow> invpst r \<Longrightarrow> \<forall>y\<in>set_tree2 r. snd y \<le> mp \<Longrightarrow> mp\<ge>b
                \<Longrightarrow> \<not> snd(pst_getmax l) \<le>mp \<Longrightarrow> max_kp (mk, mp) (a, b) l r =  pst_getmax l"
  apply(induction l rule:pst_getmax.induct)
   apply(auto simp add:max_kp_def max2_def)
  apply(auto split:tree.splits)
   apply(simp add:not_le)
   apply(subgoal_tac "ba>b")
  apply(simp add:max2_def)
    apply simp
  by(simp add:max2_def)

lemma get_kp_max: "l\<noteq>Leaf \<Longrightarrow> x<a \<Longrightarrow> get_kp \<langle>l, ((a, b), c, pst_getmax l), r\<rangle> x = get_kp l x"
  apply(induction l rule:pst_getmax.induct)
   apply auto[1]
  by simp
  
lemma pst_max3: "l\<noteq>Leaf \<Longrightarrow> invpst l \<Longrightarrow> invpst r \<Longrightarrow> \<forall>y\<in>set_tree2 r. snd y \<le> mp \<Longrightarrow> \<not> b\<le>mp \<Longrightarrow>
                x<a \<Longrightarrow> snd (pst_getmax l) \<le> mp \<Longrightarrow> max_kp (mk, mp) (a, b) l r =  (a, b)"
  by (metis UnE linorder_le_less_linear mkNode_Node2 pst_max)

lemma pst_max4: "l\<noteq>Leaf \<Longrightarrow> invpst l \<Longrightarrow> invpst r \<Longrightarrow> \<forall>y\<in>set_tree2 r. snd y \<le> mp \<Longrightarrow> \<not> b\<le>mp \<Longrightarrow>
                x<a \<Longrightarrow> \<not> snd (pst_getmax l) \<le> mp \<Longrightarrow> snd (pst_getmax l) < b  \<Longrightarrow> max_kp (mk, mp) (a, b) l r =  (a, b)"
  apply(induction l rule:pst_getmax.induct)
   apply(auto simp add:max_kp_def max2_def)
  apply(auto split:tree.splits)
  by(simp add:is_max2_def max2_def)+


lemma pst_max5: "l\<noteq>Leaf \<Longrightarrow> invpst l \<Longrightarrow> invpst r \<Longrightarrow> \<forall>y\<in>set_tree2 r. snd y \<le> mp \<Longrightarrow> \<not> b\<le>mp \<Longrightarrow>
                x<a \<Longrightarrow> \<not> snd (pst_getmax l) \<le> mp \<Longrightarrow> snd (pst_getmax l) = b  \<Longrightarrow> max_kp (mk, mp) (a, b) l r = (a, b)"
  apply(cases"snd (pst_getmax l) = b")
   apply(induction l rule:pst_getmax.induct)
    apply(auto simp add:max_kp_def max2_def)
   apply(auto split:tree.splits)
  by(simp add:is_max2_def max2_def)+
  
lemma pst_max6: "l\<noteq>Leaf \<Longrightarrow> invpst l \<Longrightarrow> invpst r \<Longrightarrow> \<forall>y\<in>set_tree2 r. snd y \<le> mp \<Longrightarrow> \<not> b\<le>mp \<Longrightarrow>
                x<a \<Longrightarrow> \<not> snd (pst_getmax l) \<le> mp \<Longrightarrow> snd (pst_getmax l) > b  \<Longrightarrow> max_kp (mk, mp) (a, b) l r = pst_getmax l"
  apply(cases"snd (pst_getmax l) = b")
   apply(induction l rule:pst_getmax.induct)
  apply(auto simp add:max_kp_def max2_def)
   apply(auto split:tree.splits)
  by(simp add:is_max2_def max2_def)+

lemma get_kp_max2: "l\<noteq>Leaf \<Longrightarrow> x<a \<Longrightarrow> get_kp \<langle>l, ((a, b), c, (a, b)), r\<rangle> x = get_kp l x"
  by auto


lemma get_kp_ltk: "invpst l \<Longrightarrow> invpst r \<Longrightarrow> \<forall>y\<in>set_tree2 r. snd y \<le> mp \<Longrightarrow> l\<noteq>Leaf \<Longrightarrow>
                 mk\<noteq>x \<Longrightarrow> x<a \<Longrightarrow> get_kp (mkNode c (mk, mp) l (a, b) r) x = get_kp l x "
  apply(cases"mp\<ge>b", cases"mp\<ge>snd(pst_getmax l)") 
    apply(simp only:mkNode_def)
  using pst_max[of l mp] apply (auto elim:pst_max)
  apply(subgoal_tac "\<forall>y\<in>set_tree2 r \<union> set_tree2 l. snd y \<le> mp")
  using mkNode_Node apply simp
  apply (metis get_kp_lt mkNode_def sup_commute)
  using pst_max apply clarsimp
    apply(auto simp add:mkNode_def)
  using pst_max2 get_kp_max  apply metis
  using pst_max3 get_kp_max2
  apply(cases"snd (pst_getmax l) \<le> mp")
   apply fastforce
  apply(cases"snd (pst_getmax l) < b")
   apply(smt (verit, best) get_kp_max2 pst_max4)
  by (smt (verit, ccfv_threshold) antisym_conv3 get_kp_max get_kp_max2 pst_max5 pst_max6)

(*********right**********)

lemma pst_maxr2: "r\<noteq>Leaf \<Longrightarrow> invpst l \<Longrightarrow> invpst r \<Longrightarrow> \<forall>y\<in>set_tree2 l. snd y \<le> mp \<Longrightarrow> mp\<ge>b
                \<Longrightarrow> \<not> snd(pst_getmax r) \<le>mp \<Longrightarrow> max_kp (mk, mp) (a, b) l r =  pst_getmax r"
  apply(induction r rule:pst_getmax.induct)
   apply(auto simp add:max_kp_def max2_def)
  apply(auto split:tree.splits)
   apply(simp add:not_le)
   apply(subgoal_tac "ba>b")
  apply(simp add:max2_def)
    apply simp
  by(simp add:max2_def)

lemma get_kp_maxr: "r\<noteq>Leaf \<Longrightarrow> x>a \<Longrightarrow> get_kp \<langle>l, ((a, b), c, pst_getmax r), r\<rangle> x = get_kp r x"
  apply(induction r rule:pst_getmax.induct)
   apply auto[1]
  by simp
  
lemma pst_maxr3: "r\<noteq>Leaf \<Longrightarrow> invpst l \<Longrightarrow> invpst r \<Longrightarrow> \<forall>y\<in>set_tree2 l. snd y \<le> mp \<Longrightarrow> \<not> b\<le>mp \<Longrightarrow>
                x<a \<Longrightarrow> snd (pst_getmax r) \<le> mp \<Longrightarrow> max_kp (mk, mp) (a, b) l r =  (a, b)"
  by (metis UnE linorder_le_less_linear mkNode_Node2 pst_max)

lemma pst_maxr4: "r\<noteq>Leaf \<Longrightarrow> invpst l \<Longrightarrow> invpst r \<Longrightarrow> \<forall>y\<in>set_tree2 l. snd y \<le> mp \<Longrightarrow> \<not> b\<le>mp \<Longrightarrow>
                x>a \<Longrightarrow> \<not> snd (pst_getmax r) \<le> mp \<Longrightarrow> snd (pst_getmax r) < b  \<Longrightarrow> max_kp (mk, mp) (a, b) l r =  (a, b)"
  apply(induction l rule:pst_getmax.induct)
   apply(auto simp add:max_kp_def max2_def)
  apply(auto split:tree.splits)
  by(simp add:is_max2_def max2_def)+

lemma pst_maxr5: "r\<noteq>Leaf \<Longrightarrow> invpst l \<Longrightarrow> invpst r \<Longrightarrow> \<forall>y\<in>set_tree2 l. snd y \<le> mp \<Longrightarrow> \<not> b\<le>mp \<Longrightarrow>
                x>a \<Longrightarrow> \<not> snd (pst_getmax r) \<le> mp \<Longrightarrow> snd (pst_getmax r) = b  \<Longrightarrow> max_kp (mk, mp) (a, b) l r = (a, b)"
  apply(cases"snd (pst_getmax l) = b")
   apply(induction l rule:pst_getmax.induct)
    apply(auto simp add:max_kp_def max2_def)
   apply(auto split:tree.splits)
  by(simp add:is_max2_def max2_def)+
  
lemma pst_maxr6: "r\<noteq>Leaf \<Longrightarrow> invpst l \<Longrightarrow> invpst r \<Longrightarrow> \<forall>y\<in>set_tree2 l. snd y \<le> mp \<Longrightarrow> \<not> b\<le>mp \<Longrightarrow>
                x>a \<Longrightarrow> \<not> snd (pst_getmax r) \<le> mp \<Longrightarrow> snd (pst_getmax r) > b  \<Longrightarrow> max_kp (mk, mp) (a, b) l r = pst_getmax r"
  apply(cases"snd (pst_getmax l) = b")
   apply(induction l rule:pst_getmax.induct)
  apply(auto simp add:max_kp_def max2_def)
   apply(auto split:tree.splits)
  by(simp add:is_max2_def max2_def)+

lemma get_kp_maxr2: "r\<noteq>Leaf \<Longrightarrow> x>a \<Longrightarrow> get_kp \<langle>l, ((a, b), c, (a, b)), r\<rangle> x = get_kp r x"
  by auto


lemma get_kp_rtk: "invpst l \<Longrightarrow> invpst r \<Longrightarrow> \<forall>y\<in>set_tree2 l. snd y \<le> mp \<Longrightarrow> r\<noteq>Leaf \<Longrightarrow>
                 mk\<noteq>x \<Longrightarrow> x>a \<Longrightarrow> get_kp (mkNode c (mk, mp) l (a, b) r) x = get_kp r x "
  apply(cases"mp\<ge>b", cases"mp\<ge>snd(pst_getmax r)") 
    apply(simp only:mkNode_def)
  using pst_max[of r mp]
    apply (auto elim:pst_max)
  apply(subgoal_tac "\<forall>y\<in>set_tree2 r \<union> set_tree2 l. snd y \<le> mp")
  using mkNode_Node apply(simp ) 
  apply (metis get_kp_rt mkNode_def sup_commute)
  using pst_max apply clarsimp
    apply(auto )
   apply(simp add:mkNode_def)
  using pst_maxr2 get_kp_maxr  apply metis
  apply(simp add:mkNode_def)
  using pst_maxr3 get_kp_maxr2
  apply(cases"snd (pst_getmax r) \<le> mp")
  apply (smt (verit, del_insts) Un_iff get_kp_maxr2 leI mkNode_Node2)
  apply(cases"snd (pst_getmax r) < b")
   apply (smt (verit, best) get_kp_maxr2 pst_maxr4)
  by (smt (verit, ccfv_threshold) antisym_conv3 get_kp_maxr get_kp_maxr2 pst_maxr5 pst_maxr6)

lemma get_kp_lt3:"x\<noteq>mk \<Longrightarrow> x<a \<Longrightarrow>  get_kp (Node l((a,b), c, (mk, mp)) r) x = get_kp l x"
  by simp


                                                                                                      theorem search_rb_priority: "invpst t \<Longrightarrow> sorted1(inorder t) \<Longrightarrow> snd(search t x) \<Longrightarrow> 
                                                                                                                          get_option_value(get_kp (fst(search t x)) x) = Suc(get_option_value(get_kp t x))"
                                                                                                      
                                                                                                        apply(induction t x rule:get_kp.induct)
                                                                                                      
                                                                                                        apply (auto split:if_splits prod.split )
                                                                                                      
                                                                                                        apply(auto simp add: is_max2_def mkNode_Node3)
                                                                                                      
                                                                                                        apply (metis (no_types, lifting) sorted_wrt_append Un_iff invpst_search get_kp_lt get_kp_ltk pst_max_Leaf)
                                                                                                      
                                                                                                        by (metis (no_types, lifting) Un_iff get_kp_rt get_kp_rtk invpst_search pst_max_Leaf sorted_cons sorted_mid_iff)


(*lemma search_rb_priority: "invpst t \<Longrightarrow> sorted1(inorder t) \<Longrightarrow> snd(search t x) \<Longrightarrow> 
                    get_option_value(get_kp (fst(search t x)) x) = Suc(get_option_value(get_kp t x))"
  apply(induction t x rule:get_kp.induct)
    apply simp
  apply (auto split:if_splits prod.split )
    prefer 3  
    apply(auto simp add: is_max2_def)
    apply (auto simp add: mkNode_Node3)
   apply (metis (no_types, lifting) Un_iff get_kp_lt get_kp_ltk invpst_search pst_max_Leaf sorted_wrt_append)
  by (metis (no_types, lifting) Un_iff get_kp_rt get_kp_rtk invpst_search pst_max_Leaf sorted_cons sorted_mid_iff)*)
(*inv_rb_apst*)


theorem search_rb_priority_no: "invpst t \<Longrightarrow> sorted1(inorder t) \<Longrightarrow> \<not>snd(search t x) \<Longrightarrow> 
                    get_option_value(get_kp (fst(search t x)) x) = get_option_value(get_kp t x)"
  apply(induction t x rule:get_kp.induct)
  apply (auto split:if_splits prod.split )
  apply (smt (verit, ccfv_threshold) Un_iff get_kp_lt get_kp_ltk invpst_search is_max2_def is_max2_insert pst_max_Leaf snd_conv sorted_mid_iff sorted_snoc)
  by (smt (verit, ccfv_SIG) Un_iff get_kp_rt get_kp_rtk invpst_search is_max2_def is_max2_insert pst_max_Leaf snd_conv sorted_cons sorted_mid_iff)


locale Tree = 
  fixes empty :: "'t"
  fixes update :: "'k \<Rightarrow> nat \<Rightarrow> 't \<Rightarrow> 't"
  fixes delete :: "'k \<Rightarrow> 't \<Rightarrow> 't"
  fixes search :: "'t \<Rightarrow> 'k \<Rightarrow> 't * bool"
  fixes inorder :: "'t \<Rightarrow> 'list"
  fixes inv_rb_apst :: "'t \<Rightarrow> bool"

  assumes rbt_is_empty: "inv_rb_apst empty"
  assumes rb_apst_update: "inv_rb_apst t \<Longrightarrow> inv_rb_apst (update x y t)"
  assumes rb_apst_delete: "inv_rb_apst t \<Longrightarrow> inv_rb_apst (delete k t)"
  assumes rb_apst_search: "inv_rb_apst t \<Longrightarrow> inv_rb_apst (fst(search t x))"
end
