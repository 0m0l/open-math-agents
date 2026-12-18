import OMAStatements.S_mo_146493

open CategoryTheory OMA.S_mo_146493
namespace OMA.AllegoryObstruction

section
variable {D : Type*} [Category D] {n : HomMeets D} {d : Converse D}

lemma lr {X Y : D} (r : X ⟶ Y) : homLE n r r := by
  letI := n X Y
  exact le_rfl

lemma lt' {X Y : D} {r s t : X ⟶ Y} (h : homLE n r s) (k : homLE n s t) :
    homLE n r t := by
  letI := n X Y
  exact le_trans h k

lemma il {X Y : D} (r s : X ⟶ Y) : homLE n (homMeet n r s) r := by
  letI := n X Y
  exact inf_le_left

lemma ir {X Y : D} (r s : X ⟶ Y) : homLE n (homMeet n r s) s := by
  letI := n X Y
  exact inf_le_right

lemma li {X Y : D} {r s t : X ⟶ Y} (h : homLE n r s) (k : homLE n r t) :
    homLE n r (homMeet n s t) := by
  letI := n X Y
  exact le_inf h k

lemma ieq {X Y : D} {r s : X ⟶ Y} (h : homLE n s r) : homMeet n r s = s := by
  letI := n X Y
  exact inf_eq_right.mpr h

lemma cv_id (al : IsAllegory n d) {X : D} : d X X (𝟙 X) = 𝟙 X := al.2.1 X
lemma cv_cv (al : IsAllegory n d) {X Y : D} (r : X ⟶ Y) : d Y X (d X Y r) = r := al.1 X Y r
lemma cv_comp (al : IsAllegory n d) {X Y Z : D} (r : X ⟶ Y) (s : Y ⟶ Z) :
    d X Z (r ≫ s) = d Y Z s ≫ d X Y r := al.2.2.1 X Y Z r s
lemma cv_mono (al : IsAllegory n d) {X Y : D} {r s : X ⟶ Y} (h : homLE n r s) :
    homLE n (d X Y r) (d X Y s) := al.2.2.2.1 X Y r s h
lemma cm (al : IsAllegory n d) {X Y Z : D} {r r' : X ⟶ Y} {s s' : Y ⟶ Z}
    (h : homLE n r r') (k : homLE n s s') : homLE n (r ≫ s) (r' ≫ s') :=
  al.2.2.2.2.1 X Y Z r r' s s' h k
lemma modular (al : IsAllegory n d) {X Y Z : D} (r : X ⟶ Y) (s : Y ⟶ Z) (t : X ⟶ Z) :
    homLE n (homMeet n (r ≫ s) t) (homMeet n r (t ≫ d Y Z s) ≫ s) :=
  al.2.2.2.2.2 X Y Z r s t

abbrev Edge (n : HomMeets D) (d : Converse D) {W X Y : D}
    (f : W ⟶ X) (g : W ⟶ Y) (r : X ⟶ Y) := homLE n (d W X f ≫ g) r

lemma rev (al : IsAllegory n d) {W X Y : D} {f : W ⟶ X} {g : W ⟶ Y} {r : X ⟶ Y}
    (h : Edge n d f g r) : Edge n d g f (d X Y r) := by
  have hh := cv_mono al h
  rwa [cv_comp al, cv_cv al] at hh

lemma walk (al : IsAllegory n d) {W X Y Z : D} {f : W ⟶ X} {g : W ⟶ Y} {h : W ⟶ Z}
    {r : X ⟶ Y} {s : Y ⟶ Z} (hg : IsAllegoryMap n d g)
    (hr : Edge n d f g r) (hs : Edge n d g h s) : Edge n d f h (r ≫ s) := by
  refine lt' ?_ (cm al hr hs)
  have hh := cm al (lr (d W X f)) (cm al hg.1 (lr h))
  simpa only [Category.id_comp, Category.assoc] using hh

lemma maps (al : IsAllegory n d) {W X Y : D} {k : W ⟶ X} {f : X ⟶ Y}
    (hk : IsAllegoryMap n d k) (hf : IsAllegoryMap n d f) : IsAllegoryMap n d (k ≫ f) := by
  constructor
  · rw [cv_comp al]
    refine lt' hk.1 ?_
    have hh := cm al (lr k) (cm al hf.1 (lr (d W X k)))
    simpa only [Category.id_comp, Category.assoc] using hh
  · rw [cv_comp al]
    refine lt' ?_ hf.2
    have hh := cm al (lr (d X Y f)) (cm al hk.2 (lr f))
    simpa only [Category.id_comp, Category.assoc] using hh

lemma lift_edge (al : IsAllegory n d) {V W X Y : D} {k : V ⟶ W} {f : W ⟶ X} {g : W ⟶ Y}
    {r : X ⟶ Y} (hk : IsAllegoryMap n d k) (hr : Edge n d f g r) :
    Edge n d (k ≫ f) (k ≫ g) r := by
  change homLE n (d V X (k ≫ f) ≫ (k ≫ g)) r
  rw [cv_comp al]
  refine lt' ?_ hr
  have hh := cm al (lr (d W X f)) (cm al hk.2 (lr g))
  simpa only [Category.id_comp, Category.assoc] using hh

lemma lower_edge (al : IsAllegory n d) {V W X Y : D} {k : V ⟶ W} {f : W ⟶ X} {g : W ⟶ Y}
    {r : X ⟶ Y} (hk : d V W k ≫ k = 𝟙 W) (hr : Edge n d (k ≫ f) (k ≫ g) r) :
    Edge n d f g r := by
  change homLE n (d V X (k ≫ f) ≫ (k ≫ g)) r at hr
  rw [cv_comp al, Category.assoc, ← Category.assoc (d V W k) k, hk, Category.id_comp] at hr
  exact hr

lemma split_edge (al : IsAllegory n d) (tab : IsTabular n d) {W X Y Z : D} {f : W ⟶ X} {g : W ⟶ Z}
    {r : X ⟶ Y} {s : Y ⟶ Z} (hf : IsAllegoryMap n d f) (hg : IsAllegoryMap n d g)
    (hr : Edge n d f g (r ≫ s)) :
    ∃ (V : D) (k : V ⟶ W) (j : V ⟶ Y),
      IsAllegoryMap n d k ∧ IsAllegoryMap n d j ∧ d V W k ≫ k = 𝟙 W ∧
      Edge n d (k ≫ f) j r ∧ Edge n d j (k ≫ g) s := by
  let t := homMeet n (f ≫ r) (g ≫ d Y Z s)
  obtain ⟨V, k, j, hk, hj, ht, _⟩ := tab W Y t
  have h₀ : homLE n (𝟙 W) ((f ≫ r) ≫ (s ≫ d W Z g)) := by
    have h₁ := cm al hf.1 hg.1
    have h₂ := cm al (lr f) (cm al hr (lr (d W Z g)))
    exact lt' (by simpa only [Category.id_comp] using h₁)
      (by simpa only [Category.assoc] using h₂)
  have h₁ : homLE n (𝟙 W) (t ≫ (s ≫ d W Z g)) := by
    have hh := modular al (f ≫ r) (s ≫ d W Z g) (𝟙 W)
    rwa [ieq h₀, Category.id_comp, cv_comp al, cv_cv al] at hh
  have h₂ : homLE n (𝟙 W) (d V W k ≫ (j ≫ s ≫ d W Z g)) := by
    simpa only [← ht, Category.assoc] using h₁
  have h₃ : homLE n (𝟙 W) (d V W k ≫ k) := by
    have h₄ := cv_mono al h₂
    rw [cv_id al, cv_comp al, cv_cv al] at h₄
    have hh := modular al (d V W (j ≫ s ≫ d W Z g)) k (𝟙 W)
    rw [ieq h₄, Category.id_comp] at hh
    exact lt' hh (cm al (ir _ _) (lr k))
  have hcover : d V W k ≫ k = 𝟙 W := by
    letI := n W W
    exact le_antisymm hk.2 h₃
  have hleft : Edge n d (k ≫ f) j r := by
    change homLE n (d V X (k ≫ f) ≫ j) r
    rw [cv_comp al, Category.assoc, ht]
    refine lt' (cm al (lr _) (il (f ≫ r) (g ≫ d Y Z s))) ?_
    simpa only [Category.assoc, Category.id_comp] using
      (cm al hf.2 (lr r))
  have hright : Edge n d (k ≫ g) j (d Y Z s) := by
    change homLE n (d V Z (k ≫ g) ≫ j) (d Y Z s)
    rw [cv_comp al, Category.assoc, ht]
    refine lt' (cm al (lr _) (ir (f ≫ r) (g ≫ d Y Z s))) ?_
    simpa only [Category.assoc, Category.id_comp] using
      (cm al hg.2 (lr (d Y Z s)))
  refine ⟨V, k, j, hk, hj, hcover, hleft, ?_⟩
  simpa only [cv_cv al] using rev al hright

lemma obstruction (al : IsAllegory n d) (tab : IsTabular n d) {X : D}
    (p q v z : X ⟶ X) (hp : d X X p = p)
    (hstart : homLE n p (q ≫ v)) (hq : homLE n q (p ≫ p)) (hv : homLE n v (p ≫ p))
    (h₁ : homLE n (homMeet n (p ≫ v) (p ≫ p)) v)
    (h₂ : homLE n (homMeet n (q ≫ p) (p ≫ p)) q)
    (h₃ : homLE n (homMeet n (homMeet n (v ≫ p) (p ≫ q)) (p ≫ p)) z)
    (hz : homLE n (p ≫ z ≫ p) z) : homLE n p z := by
  obtain ⟨W, f, g, hf, hg, he, _⟩ := tab X X p
  have hef : Edge n d f g p := by
    change homLE n (d W X f ≫ g) p
    rw [he]
    exact lr p
  obtain ⟨V, k, j, hk, hj, kc, af, bg⟩ := split_edge al tab hf hg (lt' hef hstart)
  obtain ⟨U, l, i, hl, hi, lc, fi, ij⟩ := split_edge al tab (maps al hk hf) hj (lt' af hq)
  obtain ⟨S, b, o, hb, ho, bc, jo, og⟩ := split_edge al tab (maps al hl hj)
    (maps al hl (maps al hk hg)) (lt' (lift_edge al hl bg) hv)
  have fi' : Edge n d (b ≫ (l ≫ (k ≫ f))) (b ≫ i) p := lift_edge al hb fi
  have ij' : Edge n d (b ≫ i) (b ≫ (l ≫ j)) p := lift_edge al hb ij
  have jg' : Edge n d (b ≫ (l ≫ j)) (b ≫ (l ≫ (k ≫ g))) v := lift_edge al hb (lift_edge al hl bg)
  have fj' : Edge n d (b ≫ (l ≫ (k ≫ f))) (b ≫ (l ≫ j)) q := lift_edge al hb (lift_edge al hl af)
  have fg' : Edge n d (b ≫ (l ≫ (k ≫ f))) (b ≫ (l ≫ (k ≫ g))) p := lift_edge al hb (lift_edge al hl (lift_edge al hk hef))
  have if' : Edge n d (b ≫ i) (b ≫ (l ≫ (k ≫ f))) p := by simpa only [hp] using rev al fi'
  have go' : Edge n d (b ≫ (l ≫ (k ≫ g))) o p := by simpa only [hp] using rev al og
  have hmf := maps al hb (maps al hl (maps al hk hf))
  have hmg := maps al hb (maps al hl (maps al hk hg))
  have hmj := maps al hb (maps al hl hj)
  have ig : Edge n d (b ≫ i) (b ≫ (l ≫ (k ≫ g))) v :=
    lt' (li (walk al hmj ij' jg') (walk al hmf if' fg')) h₁
  have fo : Edge n d (b ≫ (l ≫ (k ≫ f))) o q :=
    lt' (li (walk al hmj fj' jo) (walk al hmg fg' go')) h₂
  have io : Edge n d (b ≫ i) o z :=
    lt' (li (li (walk al hmg ig go') (walk al hmf if' fo)) (walk al hmj ij' jo)) h₃
  have hfz := lt' (walk al (maps al hb hi) fi' (walk al ho io og)) hz
  have hfz' := lower_edge al kc (lower_edge al lc (lower_edge al bc hfz))
  change homLE n (d W X f ≫ g) z at hfz'
  rwa [he] at hfz'

end

universe u
abbrev A := ULift.{u} (Fin 4)
abbrev Q := Set A.{u}

def inv (a : Fin 4) : Fin 4 := if a = 2 then 3 else if a = 3 then 2 else a

def ok (a b k : Fin 4) : Prop :=
  if a = 0 then k = b else if b = 0 then k = a else
  if a = 1 ∧ b = 1 then k ≠ 1 else
  if a = 1 then k = 1 ∨ k = b else
  if b = 1 then k = 1 ∨ k = a else
  if a = b then k = a else True

instance (a b k : Fin 4) : Decidable (ok a b k) := by unfold ok; infer_instance

def mul (r s : Q.{u}) : Q.{u} := {k | ∃ a ∈ r, ∃ b ∈ s, ok a.down b.down k.down}
def cv (r : Q.{u}) : Q.{u} := {k | (⟨inv k.down⟩ : A.{u}) ∈ r}

lemma at_assoc : ∀ a b c k : Fin 4,
    (∃ i, ok a b i ∧ ok i c k) ↔ ∃ j, ok b c j ∧ ok a j k := by decide
lemma at_inv : ∀ a : Fin 4, inv (inv a) = a := by decide
lemma at_comp : ∀ a b k : Fin 4, ok a b (inv k) ↔ ok (inv b) (inv a) k := by decide
lemma at_mod : ∀ a b k : Fin 4, ok a b k → ok k (inv b) a := by decide

lemma mul_assoc' (r s t : Q.{u}) : mul (mul r s) t = mul r (mul s t) := by
  ext k
  change (∃ i : A.{u}, (∃ a ∈ r, ∃ b ∈ s, ok a.down b.down i.down) ∧ ∃ c ∈ t, ok i.down c.down k.down) ↔
    (∃ a ∈ r, ∃ j : A.{u}, (∃ b ∈ s, ∃ c ∈ t, ok b.down c.down j.down) ∧ ok a.down j.down k.down)
  constructor
  · rintro ⟨i, ⟨a, ha, b, hb, hab⟩, c, hc, hi⟩
    obtain ⟨j, hj, h⟩ := (at_assoc a.down b.down c.down k.down).mp ⟨i.down, hab, hi⟩
    exact ⟨a, ha, ⟨j⟩, ⟨b, hb, c, hc, hj⟩, h⟩
  · rintro ⟨a, ha, j, ⟨b, hb, c, hc, hj⟩, h⟩
    obtain ⟨i, hab, hi⟩ := (at_assoc a.down b.down c.down k.down).mpr ⟨j.down, hj, h⟩
    exact ⟨⟨i⟩, ⟨a, ha, b, hb, hab⟩, c, hc, hi⟩

abbrev C := ULift.{u} Unit

instance : SmallCategory C.{u} where
  Hom _ _ := Q.{u}
  id _ := {⟨0⟩}
  comp := mul
  id_comp := by
    intro _ _ r
    ext k
    change (∃ a : A.{u}, a = ⟨0⟩ ∧ ∃ b ∈ r, ok a.down b.down k.down) ↔ k ∈ r
    simp [ok, ← ULift.down_inj]
  comp_id := by
    intro _ _ r
    ext k
    change (∃ a ∈ r, ∃ b : A.{u}, b = ⟨0⟩ ∧ ok a.down b.down k.down) ↔ k ∈ r
    have h (a : Fin 4) : ok a 0 k.down ↔ k.down = a := by
      by_cases ha : a = 0 <;> simp [ok, ha]
    simp [h, ← ULift.down_inj]
  assoc := fun r s t => mul_assoc' r s t

abbrev m : HomMeets C.{u} := fun _ _ => inferInstanceAs (SemilatticeInf Q.{u})
abbrev c : Converse C.{u} := fun _ _ => cv

lemma allegory : IsAllegory m.{u} c.{u} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ r
    change Q.{u} at r
    change cv (cv r) = r
    ext k
    change (⟨inv (inv k.down)⟩ : A.{u}) ∈ r ↔ k ∈ r
    rw [at_inv]
  · intro _
    change cv ({⟨0⟩} : Q.{u}) = {⟨0⟩}
    ext ⟨k⟩
    change (⟨inv k⟩ : A.{u}) = ⟨0⟩ ↔ (⟨k⟩ : A.{u}) = ⟨0⟩
    simp only [← ULift.down_inj]
    fin_cases k <;> decide
  · intro _ _ _ r s
    change Q.{u} at r s
    change cv (mul r s) = mul (cv s) (cv r)
    ext k
    change (∃ a ∈ r, ∃ b ∈ s, ok a.down b.down (inv k.down)) ↔
      (∃ b : A.{u}, (⟨inv b.down⟩ : A.{u}) ∈ s ∧
       ∃ a : A.{u}, (⟨inv a.down⟩ : A.{u}) ∈ r ∧ ok b.down a.down k.down)
    constructor
    · rintro ⟨a, ha, b, hb, h⟩
      exact ⟨⟨inv b.down⟩, by simpa [at_inv], ⟨inv a.down⟩, by simpa [at_inv], (at_comp _ _ _).mp h⟩
    · rintro ⟨b, hb, a, ha, h⟩
      exact ⟨⟨inv a.down⟩, ha, ⟨inv b.down⟩, hb, (at_comp (inv a.down) (inv b.down) k.down).mpr (by simpa [at_inv])⟩
  · intro _ _ _ _ h k hk
    exact h hk
  · intro _ _ _ r r' s s' hr hs k hk
    change Q.{u} at r r' s s'
    change ∃ a ∈ r, ∃ b ∈ s, ok a.down b.down k.down at hk
    change ∃ a ∈ r', ∃ b ∈ s', ok a.down b.down k.down
    obtain ⟨a, ha, b, hb, h⟩ := hk
    exact ⟨a, hr ha, b, hs hb, h⟩
  · intro _ _ _ r s t k hk
    change Q.{u} at r s t
    change (∃ a ∈ r, ∃ b ∈ s, ok a.down b.down k.down) ∧ k ∈ t at hk
    change ∃ a : A.{u}, (a ∈ r ∧ ∃ x ∈ t, ∃ y : A.{u},
      (⟨inv y.down⟩ : A.{u}) ∈ s ∧ ok x.down y.down a.down) ∧
      ∃ b ∈ s, ok a.down b.down k.down
    obtain ⟨⟨a, ha, b, hb, h⟩, ht⟩ := hk
    exact ⟨a, ⟨ha, k, ht, ⟨inv b.down⟩, by simpa [at_inv], at_mod _ _ _ h⟩, b, hb, h⟩

def fp (r s : Finset (Fin 4)) : Finset (Fin 4) :=
  Finset.univ.filter (fun k => ∃ a : Fin 4, a ∈ r ∧ ∃ b : Fin 4, b ∈ s ∧ ok a b k)

abbrev emb (r : Finset (Fin 4)) : Q.{u} := { k | k.down ∈ r }

lemma emb_mul (r s : Finset (Fin 4)) : mul (emb r) (emb s) = emb.{u} (fp r s) := by
  ext k
  change (∃ a : A.{u}, a.down ∈ r ∧ ∃ b : A.{u}, b.down ∈ s ∧ ok a.down b.down k.down) ↔ k.down ∈ fp r s
  simp only [fp, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨a.down, ha, b.down, hb, h⟩
  · rintro ⟨a, ha, b, hb, h⟩
    exact ⟨⟨a⟩, ha, ⟨b⟩, hb, h⟩

lemma emb_inf (r s : Finset (Fin 4)) : emb r ⊓ emb s = emb.{u} (r ∩ s) := by
  ext k
  exact Finset.mem_inter.symm

lemma emb_le {r s : Finset (Fin 4)} (h : r ⊆ s) : emb.{u} r ≤ emb s := fun _ hk => h hk

lemma not_le_empty : ¬ emb.{u} {1} ≤ emb ∅ := by
  intro h
  have hh : (1 : Fin 4) ∈ (∅ : Finset (Fin 4)) := @h ⟨1⟩ (Finset.mem_singleton_self _)
  simp at hh

lemma emb_cv : cv (emb.{u} {1}) = emb {1} := by
  ext ⟨k⟩
  change inv k ∈ ({1} : Finset (Fin 4)) ↔ k ∈ ({1} : Finset (Fin 4))
  fin_cases k <;> decide

abbrev obj : C.{u} := ⟨()⟩

end OMA.AllegoryObstruction

open OMA.AllegoryObstruction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_146493.main) := by
  intro h
  obtain ⟨D, catD, hD⟩ := (h.1 C m c allegory).1
  letI := catD
  obtain ⟨n, d, F, al, tab, _, _, faithful, meet, conv⟩ := hD
  letI := faithful
  letI := m obj obj
  let a : obj ⟶ obj := emb {1}
  let b : obj ⟶ obj := emb {2}
  let e : obj ⟶ obj := emb {3}
  let z : obj ⟶ obj := emb ∅
  have preserve (r s : obj ⟶ obj) (hr : homLE m r s) : homLE n (F.map r) (F.map s) := by
    have he : homMeet m r s = r := inf_eq_left.mpr hr
    letI := n (F.obj obj) (F.obj obj)
    exact inf_eq_left.mp ((meet obj obj r s).symm.trans (congrArg F.map he))
  have hp : d _ _ (F.map a) = F.map a := by
    rw [← conv]
    exact congrArg F.map emb_cv
  have bad := obstruction al tab (F.map a) (F.map b) (F.map e) (F.map z) hp
    (by
      rw [← F.map_comp]
      apply preserve
      change a ≤ mul b e
      simp only [a, b, e, emb_mul]
      exact emb_le (by decide))
    (by
      rw [← F.map_comp]
      apply preserve
      change b ≤ mul a a
      simp only [a, b, emb_mul]
      exact emb_le (by decide))
    (by
      rw [← F.map_comp]
      apply preserve
      change e ≤ mul a a
      simp only [a, e, emb_mul]
      exact emb_le (by decide))
    (by
      rw [← F.map_comp, ← F.map_comp, ← meet]
      apply preserve
      change mul a e ⊓ mul a a ≤ e
      simp only [a, e, emb_mul, emb_inf]
      exact emb_le (by decide))
    (by
      rw [← F.map_comp, ← F.map_comp, ← meet]
      apply preserve
      change mul b a ⊓ mul a a ≤ b
      simp only [a, b, emb_mul, emb_inf]
      exact emb_le (by decide))
    (by
      rw [← F.map_comp, ← F.map_comp, ← F.map_comp, ← meet, ← meet]
      apply preserve
      change (mul e a ⊓ mul a b) ⊓ mul a a ≤ z
      simp only [a, b, e, z, emb_mul, emb_inf]
      exact emb_le (by decide))
    (by
      rw [← F.map_comp, ← F.map_comp]
      apply preserve
      change mul a (mul z a) ≤ z
      simp only [a, z, emb_mul]
      exact emb_le (by decide))
  have hb : homMeet n (F.map a) (F.map z) = F.map a := by
    letI := n (F.obj obj) (F.obj obj)
    exact inf_eq_left.mpr bad
  have ha : homMeet m a z = a := F.map_injective ((meet obj obj a z).trans hb)
  exact not_le_empty (inf_eq_left.mp ha)