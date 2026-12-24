import OMAStatements.S_mo_472789

open OMA.S_mo_472789

namespace TorsorProof

variable {S : SiteData} {G : GroupSheaf S} {T U V W : S.Obj}
  {A B : GTorsor G T} {f : S.Hom U T}

noncomputable def diff (E : GTorsor G T) (x y : E.presheaf.Sect f) : G.Sect U :=
  Classical.choose (E.act_surj x y)

lemma spec (E : GTorsor G T) (x y : E.presheaf.Sect f) :
    E.act x (diff E x y) = y :=
  Classical.choose_spec (E.act_surj x y)

lemma natural (E : GTorsor G T) {g : S.Hom V T} (h : S.Hom U V)
    (e : S.comp h g = f) (x y : E.presheaf.Sect g) :
    diff E (E.presheaf.res h e x) (E.presheaf.res h e y) = G.res h (diff E x y) := by
  apply E.act_inj (E.presheaf.res h e x)
  rw [spec, ← E.act_nat, spec]

lemma mor_ext {p q : LocalTorsorMor A B f}
    (h : ∀ {W} (k : S.Hom W U) {l : S.Hom W T} (e : S.comp k f = l)
      (x : A.presheaf.Sect l), p.map k e x = q.map k e x) : p = q := by
  cases p
  cases q
  congr 1
  funext W k l e x
  exact h k e x

lemma map_eq (p : LocalTorsorMor A B f) {k j : S.Hom W U} (h : k = j)
    {l : S.Hom W T} (e : S.comp k f = l) (d : S.comp j f = l)
    (x : A.presheaf.Sect l) : p.map k e x = p.map j d x := by
  subst j
  rfl

noncomputable def based (x : A.presheaf.Sect f) (y : B.presheaf.Sect f) :
    LocalTorsorMor A B f where
  map := fun {_} k {_} e z => B.act (B.presheaf.res k e y) (diff A (A.presheaf.res k e x) z)
  map_nat := by
    intro W₁ W₂ k₁ k₂ l₁ l₂ m h e d z
    subst k₁
    have r : S.comp m l₂ = l₁ := by rw [← d, ← S.comp_assoc, e]
    rw [B.act_nat, B.presheaf.res_comp, ← natural A m r, A.presheaf.res_comp]
  map_act := by
    intro W k l e z a
    rw [B.act_mul]
    apply congrArg (B.act _)
    apply A.act_inj (A.presheaf.res k e x)
    rw [spec, ← A.act_mul, spec]

def ev (p : LocalTorsorMor A B f) (x : A.presheaf.Sect f) :=
  p.map (S.id U) (S.id_comp f) x

lemma ev_nat (p : LocalTorsorMor A B f) (x : A.presheaf.Sect f)
    (k : S.Hom W U) {l : S.Hom W T} (e : S.comp k f = l) :
    p.map k e (A.presheaf.res k e x) = B.presheaf.res k e (ev p x) :=
  p.map_nat k (S.comp_id k) e (S.id_comp f) x

lemma based_ev (p : LocalTorsorMor A B f) (x : A.presheaf.Sect f) :
    based (A := A) (B := B) x (ev p x) = p := by
  apply mor_ext
  intro W k l e z
  dsimp only [based]
  rw [← ev_nat, ← p.map_act, spec]

lemma ev_based (x : A.presheaf.Sect f) (y : B.presheaf.Sect f) :
    ev (based (A := A) (B := B) x y) x = y := by
  dsimp only [ev, based]
  rw [A.presheaf.res_id, B.presheaf.res_id]
  have h : diff A x x = G.one := A.act_inj x ((spec A x x).trans (A.act_one x).symm)
  rw [h, B.act_one]

def makeIso (F H : Presheaf S T)
    (a : ∀ {U} (f : S.Hom U T), F.Sect f → H.Sect f)
    (b : ∀ {U} (f : S.Hom U T), H.Sect f → F.Sect f)
    (nat : ∀ {U V} {f : S.Hom U T} {g : S.Hom V T} (h : S.Hom U V)
      (e : S.comp h g = f) (z : F.Sect g), a f (F.res h e z) = H.res h e (a g z))
    (left : ∀ {U} (f : S.Hom U T) (z : F.Sect f), b f (a f z) = z)
    (right : ∀ {U} (f : S.Hom U T) (z : H.Sect f), a f (b f z) = z) :
    PresheafIso F H where
  toFun := a
  invFun := b
  toFun_nat := nat
  invFun_nat := by
    intro U V f g h e z
    rw [← left f (F.res h e (b g z)), nat, right]
  left_inv := left
  right_inv := right

lemma ev_res {g : S.Hom V T} (h : S.Hom U V) (e : S.comp h g = f)
    (p : LocalTorsorMor A B g) (x : A.presheaf.Sect g) :
    ev (resLocalTorsorMor h e p) (A.presheaf.res h e x) =
      B.presheaf.res h e (ev p x) :=
  (map_eq p (S.id_comp h) _ e _).trans (ev_nat p x h e)

noncomputable def localIso (x : A.presheaf.Sect f) (y : B.presheaf.Sect f) :
    PresheafIso (pullbackPresheaf (isomPresheaf A B) f) (groupPresheaf G U) := by
  refine makeIso _ _
    (fun {_} k p => diff B (B.presheaf.res k rfl y)
      (ev (A := A) (B := B) p (A.presheaf.res k rfl x)))
    (fun {_} k a => based (A := A) (B := B) (A.presheaf.res k rfl x)
      (B.act (B.presheaf.res k rfl y) a)) ?_ ?_ ?_
  · intro W Z k j h e p
    subst k
    change LocalTorsorMor A B (S.comp j f) at p
    dsimp only [pullbackPresheaf, isomPresheaf, groupPresheaf]
    have r := (S.comp_assoc h j f).symm
    rw [← A.presheaf.res_comp h j r rfl, ← B.presheaf.res_comp h j r rfl,
      ev_res, natural]
  · intro W k p
    rw [spec]
    exact based_ev _ _
  · intro W k a
    rw [ev_based]
    exact B.act_inj _ (spec B _ _)

noncomputable def trivialIso (G : GroupSheaf S) (T : S.Obj) :
    PresheafIso (isomPresheaf (trivialTorsor G T) (trivialTorsor G T))
      (groupPresheaf G T) := by
  let E := trivialTorsor G T
  refine makeIso _ _
    (fun {_} k p => ev (A := E) (B := E) (f := k) p G.one)
    (fun {_} k a => based (A := E) (B := E) (f := k) G.one a) ?_ ?_ ?_
  · intro W Z k j h e p
    have r := ev_res (A := E) (B := E) h e p G.one
    change ev (resLocalTorsorMor h e p) (G.res h G.one) = G.res h (ev (A := E) (B := E) p G.one) at r
    rw [G.res_one] at r
    exact r
  · intro W k p
    exact based_ev _ _
  · intro W k a
    exact ev_based _ _

lemma common (A B : GTorsor G T) :
    ∃ (U : S.Obj) (u : S.Hom U T), S.isFppfCover u ∧
      Nonempty (A.presheaf.Sect u) ∧ Nonempty (B.presheaf.Sect u) := by
  obtain ⟨_, a, ha, ⟨x⟩⟩ := A.fppf_nonempty
  obtain ⟨_, b, hb, ⟨y⟩⟩ := B.fppf_nonempty
  obtain ⟨W, i, j, e, hj⟩ := S.fppf_pullback a b ha
  exact ⟨W, S.comp j b, S.fppf_comp hj hb,
    ⟨A.presheaf.res i e x⟩, ⟨B.presheaf.res j rfl y⟩⟩

variable (c : isCommutativeGroupSheaf G)

def shift (c : isCommutativeGroupSheaf G) (p : LocalTorsorMor A B f) (a : G.Sect U) :
    LocalTorsorMor A B f where
  map := fun {_} k {_} e x => B.act (p.map k e x) (G.res k a)
  map_nat := by
    intro W Z k j l n h r e d x
    subst k
    rw [p.map_nat h rfl e d, B.act_nat, G.res_comp]
  map_act := by
    intro W k l e x b
    rw [p.map_act, B.act_mul, B.act_mul, c W b]

lemma coverPoint (A : GTorsor G T) (f : S.Hom U T) :
    ∃ (V : S.Obj) (k : S.Hom V U), S.isFppfCover k ∧
      Nonempty (A.presheaf.Sect (S.comp k f)) := by
  obtain ⟨_, u, hu, ⟨x⟩⟩ := A.fppf_nonempty
  obtain ⟨V, i, k, e, hk⟩ := S.fppf_pullback u f hu
  exact ⟨V, k, hk, ⟨A.presheaf.res i e x⟩⟩

noncomputable def delta (p q : LocalTorsorMor A B f) (k : S.Hom W U)
    {l : S.Hom W T} (e : S.comp k f = l) (x : A.presheaf.Sect l) :=
  diff B (p.map k e x) (q.map k e x)

include c in
lemma independent (p q : LocalTorsorMor A B f) (k : S.Hom W U)
    {l : S.Hom W T} (e : S.comp k f = l) (x y : A.presheaf.Sect l) :
    delta p q k e x = delta p q k e y := by
  obtain ⟨b, rfl⟩ := A.act_surj x y
  unfold delta
  apply B.act_inj (p.map k e (A.act x b))
  rw [spec, p.map_act, q.map_act, B.act_mul, c W b, ← B.act_mul, spec]

include c in
lemma compareRes (p q : LocalTorsorMor A B f)
    (k : S.Hom V U) (j : S.Hom W U) {l : S.Hom V T} {n : S.Hom W T}
    (e : S.comp k f = l) (d : S.comp j f = n)
    (x : A.presheaf.Sect l) (y : A.presheaf.Sect n)
    {Z : S.Obj} (i : S.Hom Z V) (t : S.Hom Z W) (r : S.comp i k = S.comp t j) :
    G.res i (delta p q k e x) = G.res t (delta p q j d y) := by
  have a : S.comp i l = S.comp (S.comp i k) f := by rw [S.comp_assoc, e]
  have b : S.comp t n = S.comp (S.comp i k) f := by rw [r, S.comp_assoc, d]
  have h := independent c p q (S.comp i k) rfl (A.presheaf.res i a x) (A.presheaf.res t b y)
  unfold delta at *
  rw [p.map_nat i rfl rfl e, q.map_nat i rfl rfl e,
    p.map_nat t r.symm rfl d, q.map_nat t r.symm rfl d, natural, natural] at h
  exact h

include c in
lemma transitive (p q : LocalTorsorMor A B f) :
    ∃ a : G.Sect U, shift c p a = q := by
  obtain ⟨V, k, hk, ⟨x⟩⟩ := coverPoint A f
  obtain ⟨a, ha⟩ := G.sheaf_glue k (delta p q k rfl x) hk
    (fun i t r => compareRes c p q k k rfl rfl x x i t r)
  refine ⟨a, mor_ext ?_⟩
  intro W j n d y
  obtain ⟨Z, i, t, r, ht⟩ := S.fppf_pullback k j hk
  have h : G.res j a = delta p q j d y := by
    apply G.sheaf_sep t _ _ ht
    rw [G.res_comp, ← r, ← G.res_comp, ha]
    exact compareRes c p q k j rfl d x y i t r
  dsimp only [shift]
  rw [h]
  exact spec B _ _

def isoTorsor (c : isCommutativeGroupSheaf G) (A B : GTorsor G T) :
    GTorsor G T where
  presheaf := isomPresheaf A B
  act := fun p a => shift c p a
  act_one := by
    intro U f p
    apply mor_ext
    intro W k l e x
    dsimp only [shift]
    rw [G.res_one, B.act_one]
  act_mul := by
    intro U f p a b
    apply mor_ext
    intro W k l e x
    dsimp only [shift]
    rw [B.act_mul, G.res_mul]
  act_nat := by
    intro U V f g h r p a
    apply mor_ext
    intro W k l e x
    dsimp only [isomPresheaf, resLocalTorsorMor, shift]
    rw [G.res_comp]
  act_inj := by
    intro U f p a b h
    obtain ⟨V, k, hk, ⟨x⟩⟩ := coverPoint A f
    apply G.sheaf_sep k _ _ hk
    apply B.act_inj ((p : LocalTorsorMor A B f).map k rfl x)
    exact congrArg (fun q : LocalTorsorMor A B f => q.map k rfl x) h
  act_surj := fun p q => transitive c p q
  fppf_nonempty := by
    obtain ⟨U, u, hu, ⟨x⟩, ⟨y⟩⟩ := common A B
    exact ⟨U, u, hu, ⟨based (A := A) (B := B) x y⟩⟩

def reverseIso {F H : Presheaf S T} (i : PresheafIso F H) : PresheafIso H F :=
  ⟨i.invFun, i.toFun, i.invFun_nat, i.toFun_nat, i.right_inv, i.left_inv⟩

lemma criterion (P : ProperNotion S) (G : GroupSheaf S) :
    isSeparatedBG P G ↔ P.isProper S.base (groupPresheaf G S.base) := by
  constructor
  · intro h
    exact P.proper_of_iso (reverseIso (trivialIso G S.base)) (h _ _ _)
  · intro h T A B
    obtain ⟨U, u, hu, ⟨x⟩, ⟨y⟩⟩ := common A B
    apply P.proper_fppf_local u _ hu
    apply P.proper_of_iso (localIso (A := A) (B := B) x y)
    exact P.proper_base_change (S.toBase U) _ h

end TorsorProof

open TorsorProof

theorem OMA.solution : type_of% @OMA.S_mo_472789.main := by
  intro S P G
  refine ⟨fun T => ⟨trivialIso G T⟩, ?_, ?_, criterion P G, ?_⟩
  · intro T A B
    obtain ⟨U, u, hu, ⟨x⟩, ⟨y⟩⟩ := common A B
    exact ⟨U, u, hu, ⟨localIso (A := A) (B := B) x y⟩⟩
  · intro c T A B
    exact ⟨isoTorsor c A B, rfl⟩
  · intro h
    have sep := (criterion P G).mpr h.2
    exact ⟨sep, fun T A B => ⟨sep T A B, isoTorsor h.1 A B, rfl⟩⟩
