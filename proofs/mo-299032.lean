import OMAStatements.S_mo_299032
import Mathlib

open OMA.S_mo_299032

namespace OMA.P_mo_299032

section FM
variable {α : Type} [DecidableEq α] {k : Type} [CommRing k]

theorem fm_ext {x y : FreeMod α k} (h : ∀ a, x.coeff a = y.coeff a) : x = y := by
  revert h
  refine Quot.inductionOn x fun l₁ => Quot.inductionOn y fun l₂ => fun h => Quot.sound h

theorem coeff_mk (l : List (k × α)) (a : α) :
    FreeMod.coeff (Quot.mk _ l : FreeMod α k) a = listCoeff l a := rfl

theorem listCoeff_nil (a : α) : listCoeff ([] : List (k × α)) a = 0 := by simp [listCoeff]
theorem listCoeff_cons (t : k × α) (l : List (k × α)) (a : α) :
    listCoeff (t :: l) a = (if t.2 = a then t.1 else 0) + listCoeff l a := by simp [listCoeff]
theorem listCoeff_append (l₁ l₂ : List (k × α)) (a : α) :
    listCoeff (l₁ ++ l₂) a = listCoeff l₁ a + listCoeff l₂ a := by
  simp [listCoeff, List.map_append, List.sum_append]
theorem listCoeff_map_neg (l : List (k × α)) (a : α) :
    listCoeff (l.map fun p => (-p.1, p.2)) a = - listCoeff l a := by
  induction l with
  | nil => simp [listCoeff]
  | cons t l ih => rw [List.map_cons, listCoeff_cons, listCoeff_cons, ih]; split_ifs <;> simp; ring
theorem listCoeff_map_smul (r : k) (l : List (k × α)) (a : α) :
    listCoeff (l.map fun p => (r * p.1, p.2)) a = r * listCoeff l a := by
  induction l with
  | nil => simp [listCoeff]
  | cons t l ih => rw [List.map_cons, listCoeff_cons, listCoeff_cons, ih]; split_ifs <;> simp; ring

instance : Zero (FreeMod α k) := ⟨FreeMod.zero⟩
instance : Add (FreeMod α k) := ⟨FreeMod.add⟩
instance : Neg (FreeMod α k) := ⟨FreeMod.neg⟩
instance : Sub (FreeMod α k) := ⟨FreeMod.sub⟩
instance : SMul k (FreeMod α k) := ⟨FreeMod.smul⟩

theorem zero_def : (FreeMod.zero : FreeMod α k) = 0 := rfl
theorem add_def (x y : FreeMod α k) : FreeMod.add x y = x + y := rfl
theorem neg_def (x : FreeMod α k) : FreeMod.neg x = -x := rfl
theorem sub_def (x y : FreeMod α k) : FreeMod.sub x y = x - y := rfl
theorem smul_def (r : k) (x : FreeMod α k) : FreeMod.smul r x = r • x := rfl

@[simp] theorem coeff_zero (a : α) : FreeMod.coeff (0 : FreeMod α k) a = 0 := by
  show listCoeff [] a = 0; simp [listCoeff]
@[simp] theorem coeff_add (x y : FreeMod α k) (a : α) :
    FreeMod.coeff (x + y) a = x.coeff a + y.coeff a := by
  refine Quot.inductionOn x fun l₁ => Quot.inductionOn y fun l₂ => ?_
  show listCoeff (l₁ ++ l₂) a = _; rw [listCoeff_append]; rfl
@[simp] theorem coeff_neg (x : FreeMod α k) (a : α) :
    FreeMod.coeff (-x) a = - x.coeff a := by
  refine Quot.inductionOn x fun l₁ => ?_
  show listCoeff _ a = _; rw [listCoeff_map_neg]; rfl
@[simp] theorem coeff_sub (x y : FreeMod α k) (a : α) :
    FreeMod.coeff (x - y) a = x.coeff a - y.coeff a := by
  show FreeMod.coeff (x + -y) a = _; simp [sub_eq_add_neg]
@[simp] theorem coeff_smul (r : k) (x : FreeMod α k) (a : α) :
    FreeMod.coeff (r • x) a = r * x.coeff a := by
  refine Quot.inductionOn x fun l₁ => ?_
  show listCoeff _ a = _; rw [listCoeff_map_smul]; rfl
@[simp] theorem coeff_single (c : k) (p a : α) :
    FreeMod.coeff (FreeMod.single c p) a = if p = a then c else 0 := by
  show listCoeff [(c, p)] a = _; simp [listCoeff]

instance : AddCommGroup (FreeMod α k) where
  add_assoc _ _ _ := fm_ext fun a => by simp [add_assoc]
  zero_add _ := fm_ext fun a => by simp
  add_zero _ := fm_ext fun a => by simp
  add_comm _ _ := fm_ext fun a => by simp [add_comm]
  neg_add_cancel _ := fm_ext fun a => by simp
  sub_eq_add_neg _ _ := fm_ext fun a => by simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module k (FreeMod α k) where
  one_smul _ := fm_ext fun a => by simp
  mul_smul _ _ _ := fm_ext fun a => by simp [mul_assoc]
  smul_zero _ := fm_ext fun a => by simp
  smul_add _ _ _ := fm_ext fun a => by simp [mul_add]
  add_smul _ _ _ := fm_ext fun a => by simp [add_mul]
  zero_smul _ := fm_ext fun a => by simp

theorem ofList_nil : (FreeMod.ofList [] : FreeMod α k) = 0 := rfl
theorem ofList_cons (t : k × α) (l : List (k × α)) :
    (FreeMod.ofList (t :: l) : FreeMod α k) = FreeMod.single t.1 t.2 + FreeMod.ofList l := rfl
theorem ofList_append (l₁ l₂ : List (k × α)) :
    (FreeMod.ofList (l₁ ++ l₂) : FreeMod α k) = FreeMod.ofList l₁ + FreeMod.ofList l₂ := rfl
theorem mk_eq_ofList (l : List (k × α)) : (Quot.mk _ l : FreeMod α k) = FreeMod.ofList l := rfl
theorem ofList_map_smul (r : k) (l : List (k × α)) :
    (FreeMod.ofList (l.map fun p => (r * p.1, p.2)) : FreeMod α k) = r • FreeMod.ofList l := rfl
theorem single_eq_smul (c : k) (p : α) :
    (FreeMod.single c p : FreeMod α k) = c • FreeMod.single 1 p := fm_ext fun a => by simp
theorem single_zero (p : α) : (FreeMod.single 0 p : FreeMod α k) = 0 := fm_ext fun a => by simp

theorem fm_induction {P : FreeMod α k → Prop} (h0 : P 0)
    (hs : ∀ c a, P (FreeMod.single c a)) (hadd : ∀ x y, P x → P y → P (x + y)) :
    ∀ x, P x := by
  intro x
  refine Quot.inductionOn x fun l => ?_
  induction l with
  | nil => exact h0
  | cons t l ih => exact hadd _ _ (hs t.1 t.2) ih

theorem listSum_eq (l : List (FreeMod α k)) : FreeMod.listSum l = l.sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [FreeMod.listSum, ih, add_def]

end FM

section GM
variable {Q : Quiver} {k : Type} [CommRing k]

theorem ep_ext {p q : ExtPath Q} (h1 : p.src = q.src) (h2 : p.arrows = q.arrows) : p = q := by
  cases p; cases q; cases h1; cases h2; rfl

theorem extTgt_append (u : Fin Q.nV) (l₁ l₂ : List (ExtArrow Q)) :
    extArrowsTgt Q u (l₁ ++ l₂) = extArrowsTgt Q (extArrowsTgt Q u l₁) l₂ := by
  induction l₁ generalizing u with
  | nil => rfl
  | cons e es ih => simp [extArrowsTgt, ih]

theorem mul_eq_some {p q r : ExtPath Q} :
    p.mul q = some r ↔ p.tgt = q.src ∧ r.src = p.src ∧ r.arrows = p.arrows ++ q.arrows := by
  constructor
  · intro hm
    unfold ExtPath.mul at hm
    split_ifs at hm with h
    cases hm
    exact ⟨h, rfl, rfl⟩
  · rintro ⟨h, h1, h2⟩
    unfold ExtPath.mul
    rw [dif_pos h]
    exact congrArg some (ep_ext h1.symm h2.symm)

theorem mul_none {p q : ExtPath Q} (h : p.tgt ≠ q.src) : p.mul q = none := by
  unfold ExtPath.mul; rw [dif_neg h]

theorem mul_some {p q : ExtPath Q} (h : p.tgt = q.src) :
    ∃ r, p.mul q = some r ∧ r.src = p.src ∧ r.arrows = p.arrows ++ q.arrows := by
  unfold ExtPath.mul; rw [dif_pos h]; exact ⟨_, rfl, rfl, rfl⟩

theorem mul_tgt {p q r : ExtPath Q} (h : p.mul q = some r) : r.tgt = q.tgt := by
  obtain ⟨h0, h1, h2⟩ := mul_eq_some.mp h
  show extArrowsTgt Q r.src r.arrows = extArrowsTgt Q q.src q.arrows
  rw [h1, h2, extTgt_append, ← h0]; rfl

theorem mul_src {p q r : ExtPath Q} (h : p.mul q = some r) : r.src = p.src :=
  (mul_eq_some.mp h).2.1

theorem path_mul_assoc (p q r : ExtPath Q) :
    (p.mul q).bind (fun s => s.mul r) = (q.mul r).bind (fun s => p.mul s) := by
  by_cases h1 : p.tgt = q.src
  · obtain ⟨s, hs, hs1, hs2⟩ := mul_some h1
    rw [hs]
    by_cases h2 : q.tgt = r.src
    · obtain ⟨s', hs', hs1', hs2'⟩ := mul_some h2
      rw [hs']
      have e1 : s.tgt = r.src := by rw [mul_tgt hs]; exact h2
      have e2 : p.tgt = s'.src := by rw [hs1']; exact h1
      obtain ⟨t, ht, ht1, ht2⟩ := mul_some e1
      obtain ⟨t', ht', ht1', ht2'⟩ := mul_some e2
      simp only [Option.bind_some, ht, ht']
      congr 1
      apply ep_ext
      · rw [ht1, ht1', hs1]
      · rw [ht2, ht2', hs2, hs2', List.append_assoc]
    · rw [mul_none h2]
      have : s.tgt ≠ r.src := by rw [mul_tgt hs]; exact h2
      simp [mul_none this]
  · rw [mul_none h1]
    by_cases h2 : q.tgt = r.src
    · obtain ⟨s', hs', hs1', hs2'⟩ := mul_some h2
      rw [hs']
      have : p.tgt ≠ s'.src := by rw [hs1']; exact h1
      simp [mul_none this]
    · rw [mul_none h2]; rfl

theorem nil_mul_path (u : Fin Q.nV) (q : ExtPath Q) :
    (ExtPath.nil u).mul q = if u = q.src then some q else none := by
  split_ifs with h
  · exact mul_eq_some.mpr ⟨h, h.symm, rfl⟩
  · exact mul_none h

theorem path_mul_nil (p : ExtPath Q) (v : Fin Q.nV) :
    p.mul (ExtPath.nil v) = if p.tgt = v then some p else none := by
  split_ifs with h
  · exact mul_eq_some.mpr ⟨h, rfl, by simp [ExtPath.nil]⟩
  · exact mul_none h

instance : Mul (GinzburgAlg Q k) := ⟨gMul⟩
theorem gMul_def (x y : GinzburgAlg Q k) : gMul x y = x * y := rfl

/-- option-valued single. -/
def oS (c : k) : Option (ExtPath Q) → GinzburgAlg Q k
  | none => 0
  | some r => FreeMod.single c r

theorem single_mul_single (c d : k) (p q : ExtPath Q) :
    (FreeMod.single c p : GinzburgAlg Q k) * FreeMod.single d q = oS (c * d) (p.mul q) := by
  show FreeMod.ofList (listFlatMap _ [(c, p)]) = _
  cases h : p.mul q with
  | none => simp [listFlatMap, h]; rfl
  | some r => simp [listFlatMap, h]; rfl

theorem g_add_mul (x x' y : GinzburgAlg Q k) : (x + x') * y = x * y + x' * y := by
  refine Quot.inductionOn x fun l₁ => Quot.inductionOn x' fun l₁' => Quot.inductionOn y fun l₂ => ?_
  show FreeMod.ofList (listFlatMap _ (l₁ ++ l₁')) = FreeMod.ofList (listFlatMap _ l₁ ++ listFlatMap _ l₁')
  simp [listFlatMap, List.flatMap_append]

theorem g_zero_mul (y : GinzburgAlg Q k) : (0 : GinzburgAlg Q k) * y = 0 := by
  refine Quot.inductionOn y fun l₂ => ?_; rfl

theorem g_single_mul_add (c : k) (p : ExtPath Q) (y y' : GinzburgAlg Q k) :
    FreeMod.single c p * (y + y') = FreeMod.single c p * y + FreeMod.single c p * y' := by
  refine Quot.inductionOn y fun l₂ => Quot.inductionOn y' fun l₂' => ?_
  show FreeMod.ofList (listFlatMap _ [(c, p)]) =
    FreeMod.ofList (listFlatMap _ [(c, p)] ++ listFlatMap _ [(c, p)])
  simp [listFlatMap, List.filterMap_append]

theorem g_single_mul_zero (c : k) (p : ExtPath Q) :
    FreeMod.single c p * (0 : GinzburgAlg Q k) = 0 := rfl

theorem g_mul_add (x y y' : GinzburgAlg Q k) : x * (y + y') = x * y + x * y' := by
  induction x using fm_induction with
  | h0 => simp [g_zero_mul]
  | hs c p => exact g_single_mul_add c p y y'
  | hadd a b ha hb => rw [g_add_mul, g_add_mul, g_add_mul, ha, hb]; abel

theorem g_mul_zero (x : GinzburgAlg Q k) : x * (0 : GinzburgAlg Q k) = 0 := by
  induction x using fm_induction with
  | h0 => exact g_zero_mul 0
  | hs c p => rfl
  | hadd a b ha hb => rw [g_add_mul, ha, hb, add_zero]

theorem oS_smul (r c : k) (o : Option (ExtPath Q)) : oS (r * c) o = r • (oS c o : GinzburgAlg Q k) := by
  cases o with
  | none => simp [oS]
  | some s => simp only [oS]; exact fm_ext fun a => by simp

theorem smul_single' (r c : k) (p : ExtPath Q) :
    r • (FreeMod.single c p : GinzburgAlg Q k) = FreeMod.single (r * c) p := fm_ext fun a => by simp

theorem g_smul_mul (r : k) (x y : GinzburgAlg Q k) : (r • x) * y = r • (x * y) := by
  induction x using fm_induction with
  | h0 => simp [g_zero_mul]
  | hs c p =>
    rw [smul_single']
    induction y using fm_induction with
    | h0 => simp [g_mul_zero]
    | hs d q => rw [single_mul_single, single_mul_single, mul_assoc, oS_smul]
    | hadd a b ha hb => rw [g_mul_add, g_mul_add, ha, hb, smul_add]
  | hadd a b ha hb => rw [smul_add, g_add_mul, g_add_mul, ha, hb, smul_add]

theorem g_mul_smul (r : k) (x y : GinzburgAlg Q k) : x * (r • y) = r • (x * y) := by
  induction x using fm_induction with
  | h0 => simp [g_zero_mul]
  | hs c p =>
    induction y using fm_induction with
    | h0 => simp [g_mul_zero]
    | hs d q => rw [smul_single', single_mul_single, single_mul_single, ← oS_smul]; ring_nf
    | hadd a b ha hb => rw [smul_add, g_mul_add, g_mul_add, ha, hb, smul_add]
  | hadd a b ha hb => rw [g_add_mul, g_add_mul, ha, hb, smul_add]

theorem oS_mul_single (c d : k) (o : Option (ExtPath Q)) (r : ExtPath Q) :
    oS c o * (FreeMod.single d r : GinzburgAlg Q k) = oS (c * d) (o.bind fun s => s.mul r) := by
  cases o with
  | none => simp [oS, g_zero_mul]
  | some s => simp [oS, single_mul_single]

theorem single_mul_oS (c d : k) (p : ExtPath Q) (o : Option (ExtPath Q)) :
    (FreeMod.single c p : GinzburgAlg Q k) * oS d o = oS (c * d) (o.bind fun s => p.mul s) := by
  cases o with
  | none => simp [oS, g_single_mul_zero]
  | some s => simp [oS, single_mul_single]

theorem g_mul_assoc (x y z : GinzburgAlg Q k) : x * y * z = x * (y * z) := by
  induction x using fm_induction with
  | h0 => simp [g_zero_mul]
  | hs c p =>
    induction y using fm_induction with
    | h0 => simp [g_zero_mul, g_mul_zero]
    | hs d q =>
      induction z using fm_induction with
      | h0 => simp [g_mul_zero]
      | hs e r =>
        rw [single_mul_single, oS_mul_single, single_mul_single, single_mul_oS, path_mul_assoc,
          mul_assoc]
      | hadd a b ha hb => rw [g_mul_add, g_mul_add, g_mul_add, ha, hb]
    | hadd a b ha hb => rw [g_mul_add, g_add_mul, g_add_mul, g_mul_add, ha, hb]
  | hadd a b ha hb => rw [g_add_mul, g_add_mul, g_add_mul, ha, hb]

theorem idem_mul_single (u : Fin Q.nV) (c : k) (q : ExtPath Q) :
    gIdem Q k u * FreeMod.single c q = if u = q.src then FreeMod.single c q else 0 := by
  unfold gIdem; rw [single_mul_single, nil_mul_path]; split_ifs <;> simp [oS]

theorem single_mul_idem (c : k) (p : ExtPath Q) (v : Fin Q.nV) :
    FreeMod.single c p * gIdem Q k v = if p.tgt = v then FreeMod.single c p else 0 := by
  unfold gIdem; rw [single_mul_single, path_mul_nil]; split_ifs <;> simp [oS]

theorem ofList_map_eq {β : Type} (l : List β) (f : β → k × ExtPath Q) :
    (FreeMod.ofList (l.map f) : GinzburgAlg Q k) = (l.map fun b => FreeMod.single (f b).1 (f b).2).sum := by
  induction l with
  | nil => rfl
  | cons b l ih => rw [List.map_cons, ofList_cons, ih]; simp

theorem gOne_eq : gOne Q k = ∑ v : Fin Q.nV, gIdem Q k v := by
  unfold gOne; rw [ofList_map_eq, Fin.sum_univ_def]; rfl

theorem g_sum_mul {ι : Type} (s : Finset ι) (f : ι → GinzburgAlg Q k) (y : GinzburgAlg Q k) :
    (∑ i ∈ s, f i) * y = ∑ i ∈ s, f i * y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [g_zero_mul]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, g_add_mul, ih]

theorem g_mul_sum {ι : Type} (s : Finset ι) (f : ι → GinzburgAlg Q k) (y : GinzburgAlg Q k) :
    y * (∑ i ∈ s, f i) = ∑ i ∈ s, y * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [g_mul_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, g_mul_add, ih]

theorem gOne_mul (x : GinzburgAlg Q k) : gOne Q k * x = x := by
  rw [gOne_eq]
  induction x using fm_induction with
  | h0 => simp [g_mul_zero]
  | hs c q => rw [g_sum_mul]; simp [idem_mul_single]
  | hadd a b ha hb => rw [g_mul_add, ha, hb]

theorem mul_gOne (x : GinzburgAlg Q k) : x * gOne Q k = x := by
  rw [gOne_eq]
  induction x using fm_induction with
  | h0 => simp [g_zero_mul]
  | hs c q => rw [g_mul_sum]; simp [single_mul_idem]
  | hadd a b ha hb => rw [g_add_mul, ha, hb]

theorem idem_mul_idem (u v : Fin Q.nV) :
    gMul (gIdem Q k u) (gIdem Q k v) = if u = v then gIdem Q k u else FreeMod.zero := by
  rw [gMul_def]; conv_lhs => rw [gIdem]
  rw [single_mul_idem]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd h1 h2
  · exact absurd h2 h1
  · rfl

end GM

section GD
variable {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)

def Dl (u : Fin Q.nV) (es : List (ExtArrow Q)) (hv : validExtArrows Q u es = true) :
    GinzburgAlg Q k := FreeMod.ofList (dArrowsList W u es hv)
def dA (e : ExtArrow Q) : GinzburgAlg Q k := FreeMod.ofList (dArrowList W e)
def Dp (p : ExtPath Q) : GinzburgAlg Q k := Dl W p.src p.arrows p.valid

theorem Dl_nil (u : Fin Q.nV) (hv) : Dl W u [] hv = 0 := rfl

theorem Dl_cons (u : Fin Q.nV) (e : ExtArrow Q) (es : List (ExtArrow Q)) (hv)
    (h2 : validExtArrows Q e.tgt es = true) :
    Dl W u (e :: es) hv = dA W e * FreeMod.single 1 ⟨e.tgt, es, h2⟩ +
      kSign k e.deg • (FreeMod.single 1 (ExtPath.ofArrow e) * Dl W e.tgt es h2) := rfl

theorem kSign_add (a b : ℕ) : kSign k (a + b) = kSign k a * kSign k b := by
  unfold kSign
  have h : (a + b) % 2 = (a % 2 + b % 2) % 2 := Nat.add_mod _ _ _
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> simp [h, ha, hb]

theorem D_add (x y : GinzburgAlg Q k) : gDiff W (x + y) = gDiff W x + gDiff W y := by
  refine Quot.inductionOn x fun l₁ => Quot.inductionOn y fun l₂ => ?_
  show FreeMod.ofList (listFlatMap _ (l₁ ++ l₂)) = FreeMod.ofList (listFlatMap _ l₁ ++ listFlatMap _ l₂)
  simp [listFlatMap, List.flatMap_append]

theorem D_zero : gDiff W (0 : GinzburgAlg Q k) = 0 := rfl

theorem D_single (c : k) (p : ExtPath Q) :
    gDiff W (FreeMod.single c p : GinzburgAlg Q k) = c • Dp W p := by
  show FreeMod.ofList (listFlatMap _ [(c, p)]) = _
  simp only [listFlatMap, List.flatMap_cons, List.flatMap_nil, List.append_nil]; rfl

theorem D_smul (r : k) (x : GinzburgAlg Q k) : gDiff W (r • x) = r • gDiff W x := by
  induction x using fm_induction with
  | h0 => rw [smul_zero, D_zero, smul_zero]
  | hs c p => rw [smul_single', D_single, D_single, mul_smul]
  | hadd a b ha hb => rw [smul_add, D_add, D_add, ha, hb, smul_add]

theorem idem_mul_ofList (u : Fin Q.nV) (l : List (k × ExtPath Q)) (h : ∀ t ∈ l, t.2.src = u) :
    gIdem Q k u * FreeMod.ofList l = FreeMod.ofList l := by
  induction l with
  | nil => exact g_mul_zero _
  | cons t l ih =>
    rw [ofList_cons, g_mul_add, idem_mul_single, if_pos (h t List.mem_cons_self).symm,
      ih (fun s hs => h s (List.mem_cons_of_mem _ hs))]

theorem dArrowList_src (e : ExtArrow Q) : ∀ t ∈ dArrowList W e, t.2.src = e.src := by
  intro t ht
  cases e with
  | orig a => simp [dArrowList] at ht
  | rev a =>
    simp only [dArrowList, cyclicDerivList, cyclicDerivTermList, List.mem_flatMap, List.mem_map,
      List.mem_filterMap] at ht
    obtain ⟨⟨c, cy⟩, _, p, ⟨r, _, hr⟩, rfl⟩ := ht
    split_ifs at hr with h1 h2
    cases hr
    rfl
  | loop v =>
    simp only [dArrowList, List.mem_append, List.mem_filterMap] at ht
    rcases ht with ⟨a, _, ha⟩ | ⟨a, _, ha⟩ <;> split_ifs at ha with h <;> cases ha <;> rfl

theorem dA_start (e : ExtArrow Q) : gIdem Q k e.src * dA W e = dA W e :=
  idem_mul_ofList _ _ (dArrowList_src W e)

theorem valid_cons {u : Fin Q.nV} {e : ExtArrow Q} {es : List (ExtArrow Q)}
    (hv : validExtArrows Q u (e :: es) = true) : e.src = u ∧ validExtArrows Q e.tgt es = true := by
  simpa [validExtArrows, Bool.and_eq_true, beq_iff_eq] using hv

theorem Dl_start (u : Fin Q.nV) (es : List (ExtArrow Q)) (hv) :
    gIdem Q k u * Dl W u es hv = Dl W u es hv := by
  cases es with
  | nil => exact g_mul_zero _
  | cons e es =>
    obtain ⟨he, h2⟩ := valid_cons hv
    rw [Dl_cons W u e es hv h2, g_mul_add, ← g_mul_assoc, ← he, dA_start, g_mul_smul, ← g_mul_assoc,
      idem_mul_single, if_pos (show e.src = (ExtPath.ofArrow e).src from rfl)]

theorem Dl_end (u : Fin Q.nV) (es : List (ExtArrow Q)) (hv) :
    Dl W u es hv * gIdem Q k (extArrowsTgt Q u es) = Dl W u es hv := by
  induction es generalizing u with
  | nil => exact g_zero_mul _
  | cons e es ih =>
    obtain ⟨he, h2⟩ := valid_cons hv
    rw [Dl_cons W u e es hv h2, g_add_mul, g_mul_assoc, single_mul_idem,
      if_pos (show (⟨e.tgt, es, h2⟩ : ExtPath Q).tgt = extArrowsTgt Q u (e :: es) from rfl), g_smul_mul,
      g_mul_assoc]
    show _ + _ • (_ * (Dl W e.tgt es h2 * gIdem Q k (extArrowsTgt Q e.tgt es))) = _
    rw [ih]

theorem Dp_start (p : ExtPath Q) : gIdem Q k p.src * Dp W p = Dp W p := Dl_start W _ _ _
theorem Dp_end (p : ExtPath Q) : Dp W p * gIdem Q k p.tgt = Dp W p := Dl_end W _ _ _

theorem path_deg_mul {p q r : ExtPath Q} (h : p.mul q = some r) : r.deg = p.deg + q.deg := by
  obtain ⟨_, _, h2⟩ := mul_eq_some.mp h
  simp [ExtPath.deg, h2]

theorem mem_gMulList {l₁ l₂ : List (k × ExtPath Q)} {y : k × ExtPath Q} (h : y ∈ gMulList l₁ l₂) :
    ∃ a ∈ l₁, ∃ b ∈ l₂, a.2.mul b.2 = some y.2 := by
  simp only [gMulList, listFlatMap, List.mem_flatMap, List.mem_map, List.mem_filterMap] at h
  obtain ⟨a, ha, z, ⟨b, hb, hz⟩, rfl⟩ := h
  cases hm : a.2.mul b.2 with
  | none => rw [hm] at hz; cases hz
  | some s => rw [hm] at hz; cases hz; exact ⟨a, ha, b, hb, hm⟩

theorem dArrowList_deg (e : ExtArrow Q) : ∀ t ∈ dArrowList W e, t.2.deg + 1 = e.deg := by
  intro t ht
  cases e with
  | orig a => simp [dArrowList] at ht
  | rev a =>
    simp only [dArrowList, cyclicDerivList, cyclicDerivTermList, List.mem_flatMap, List.mem_map,
      List.mem_filterMap] at ht
    obtain ⟨⟨c, cy⟩, _, p, ⟨r, _, hr⟩, rfl⟩ := ht
    split_ifs at hr with h1 h2
    cases hr
    have hz : ∀ l : List (Fin Q.nA), (l.map (ExtArrow.deg ∘ (ExtArrow.orig : Fin Q.nA → ExtArrow Q))).sum = 0 := by
      intro l; induction l <;> simp [ExtArrow.deg, *]
    simp only [ExtPath.deg, Deg0Path.toExt, List.map_map, hz, ExtArrow.deg]
  | loop v =>
    simp only [dArrowList, List.mem_append, List.mem_filterMap] at ht
    rcases ht with ⟨a, _, ha⟩ | ⟨a, _, ha⟩ <;> split_ifs at ha with h <;> cases ha <;>
      simp [ExtPath.deg, ExtArrow.deg]

theorem dArrowsList_deg (u : Fin Q.nV) (es : List (ExtArrow Q)) (hv) :
    ∀ t ∈ dArrowsList W u es hv, t.2.deg + 1 = (es.map ExtArrow.deg).sum := by
  induction es generalizing u with
  | nil => intro t ht; simp [dArrowsList] at ht
  | cons e es ih =>
    intro t ht
    obtain ⟨he, h2⟩ := valid_cons hv
    simp only [dArrowsList, List.mem_append, List.mem_map] at ht
    rcases ht with ht | ⟨t', ht', rfl⟩
    · obtain ⟨a, ha, b, hb, hab⟩ := mem_gMulList ht
      simp only [List.mem_singleton] at hb
      subst hb
      have := path_deg_mul hab
      have h3 := dArrowList_deg W e a ha
      simp only [ExtPath.deg] at this h3 ⊢
      simp only [List.map_cons, List.sum_cons]
      omega
    · obtain ⟨a, ha, b, hb, hab⟩ := mem_gMulList ht'
      simp only [List.mem_singleton] at ha
      subst ha
      have := path_deg_mul hab
      have h3 := ih e.tgt h2 b hb
      simp only [ExtPath.deg, ExtPath.ofArrow, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil] at this h3 ⊢
      omega

theorem isHomog_ofList (n : ℕ) (l : List (k × ExtPath Q)) (h : ∀ t ∈ l, t.2.deg = n) :
    IsHomog n (FreeMod.ofList l : GinzburgAlg Q k) := by
  intro p hp
  show listCoeff l p = 0
  induction l with
  | nil => simp [listCoeff]
  | cons t l ih =>
    rw [listCoeff_cons, ih (fun s hs => h s (List.mem_cons_of_mem _ hs))]
    have := h t List.mem_cons_self
    split_ifs with h1
    · subst h1; exact absurd this hp
    · simp

theorem listCoeff_filter (n : ℕ) (l : List (k × ExtPath Q)) (p : ExtPath Q) :
    listCoeff (l.filter fun t => decide (t.2.deg = n)) p = if p.deg = n then listCoeff l p else 0 := by
  induction l with
  | nil => simp [listCoeff]
  | cons t l ih =>
    rw [List.filter_cons]
    by_cases h1 : t.2.deg = n
    · simp only [h1, decide_true, ↓reduceIte, listCoeff_cons, ih]
      split_ifs with h2 h3 <;> try simp
      subst h2; exact absurd h1 h3
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, ih, listCoeff_cons]
      split_ifs with h2 h3 <;> try simp
      subst h3; exact absurd h2 h1

theorem homog_filter (n : ℕ) (x : GinzburgAlg Q k) (hx : IsHomog n x) :
    ∃ l : List (k × ExtPath Q), x = FreeMod.ofList l ∧ ∀ t ∈ l, t.2.deg = n := by
  revert hx
  refine Quot.inductionOn x fun l => fun hx => ?_
  refine ⟨l.filter fun t => decide (t.2.deg = n), fm_ext fun p => ?_, by simp⟩
  show listCoeff l p = listCoeff _ p
  rw [listCoeff_filter]
  split_ifs with h
  · rfl
  · exact hx p h

theorem D_ofList_mem (l : List (k × ExtPath Q)) :
    ∀ t ∈ listFlatMap (fun p => dArrowsList W p.src p.arrows p.valid) l,
      ∃ s ∈ l, t.2.deg + 1 = s.2.deg := by
  intro t ht
  simp only [listFlatMap, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨s, hs, y, hy, rfl⟩ := ht
  exact ⟨s, hs, dArrowsList_deg W _ _ _ y hy⟩

theorem D_homog (n : ℕ) (x : GinzburgAlg Q k) (hx : IsHomog (n + 1) x) : IsHomog n (gDiff W x) := by
  obtain ⟨l, rfl, hl⟩ := homog_filter _ x hx
  apply isHomog_ofList
  intro t ht
  obtain ⟨s, hs, h⟩ := D_ofList_mem W l t ht
  have := hl s hs
  omega

theorem D_homog0 (x : GinzburgAlg Q k) (hx : IsHomog 0 x) : gDiff W x = 0 := by
  obtain ⟨l, rfl, hl⟩ := homog_filter _ x hx
  show FreeMod.ofList (listFlatMap _ l) = FreeMod.ofList []
  congr 1
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro t ht
  obtain ⟨s, hs, h⟩ := D_ofList_mem W l t ht
  have := hl s hs
  omega

theorem Dp_mul_aux : ∀ (es : List (ExtArrow Q)) (u : Fin Q.nV) (hv : validExtArrows Q u es = true)
    (q r : ExtPath Q), (⟨u, es, hv⟩ : ExtPath Q).mul q = some r →
    Dp W r = Dp W ⟨u, es, hv⟩ * FreeMod.single 1 q +
      kSign k (ExtPath.deg ⟨u, es, hv⟩) • (FreeMod.single 1 ⟨u, es, hv⟩ * Dp W q) := by
  intro es
  induction es with
  | nil =>
    intro u hv q r h
    obtain ⟨h0, h1, h2⟩ := mul_eq_some.mp h
    have hr : r = q := ep_ext (by rw [h1]; exact h0) (by rw [h2]; rfl)
    subst hr
    have e1 : (FreeMod.single 1 ⟨u, [], hv⟩ : GinzburgAlg Q k) = gIdem Q k u := rfl
    have e2 : kSign k (ExtPath.deg (⟨u, [], hv⟩ : ExtPath Q)) = 1 := by simp [kSign, ExtPath.deg]
    have e3 : u = r.src := h0
    rw [e1, e2, one_smul, e3, Dp_start]
    show Dp W r = 0 * _ + Dp W r
    rw [g_zero_mul, zero_add]
  | cons e es ih =>
    intro u hv q r h
    obtain ⟨he, h2⟩ := valid_cons hv
    obtain ⟨h0, h1, h3⟩ := mul_eq_some.mp h
    obtain ⟨rs, ra, rv⟩ := r
    simp only at h1 h3
    subst rs ra
    have h4 : validExtArrows Q e.tgt (es ++ q.arrows) = true := (valid_cons rv).2
    have hp' : (⟨e.tgt, es, h2⟩ : ExtPath Q).mul q = some ⟨e.tgt, es ++ q.arrows, h4⟩ :=
      mul_eq_some.mpr ⟨h0, rfl, rfl⟩
    have IH := ih e.tgt h2 q _ hp'
    have hE : (ExtPath.ofArrow e).mul ⟨e.tgt, es, h2⟩ = some ⟨u, e :: es, hv⟩ :=
      mul_eq_some.mpr ⟨rfl, he.symm, rfl⟩
    have sE : (FreeMod.single 1 ⟨u, e :: es, hv⟩ : GinzburgAlg Q k) =
        FreeMod.single 1 (ExtPath.ofArrow e) * FreeMod.single 1 ⟨e.tgt, es, h2⟩ := by
      rw [single_mul_single, hE, one_mul]; rfl
    have sR : (FreeMod.single 1 ⟨e.tgt, es ++ q.arrows, h4⟩ : GinzburgAlg Q k) =
        FreeMod.single 1 ⟨e.tgt, es, h2⟩ * FreeMod.single 1 q := by
      rw [single_mul_single, hp', one_mul]; rfl
    have dg : ExtPath.deg (⟨u, e :: es, hv⟩ : ExtPath Q) = e.deg + ExtPath.deg ⟨e.tgt, es, h2⟩ := by
      simp [ExtPath.deg]
    show Dl W u (e :: (es ++ q.arrows)) rv = Dl W u (e :: es) hv * _ + _
    rw [Dl_cons W u e (es ++ q.arrows) rv h4, Dl_cons W u e es hv h2, sE, dg, kSign_add, sR]
    show _ + _ • (_ * Dp W ⟨e.tgt, es ++ q.arrows, h4⟩) = _
    rw [IH]
    simp only [g_add_mul, g_smul_mul, g_mul_assoc, g_mul_add, g_mul_smul, smul_add, smul_smul]
    simp only [Dp]
    abel

theorem Dp_mul (p q r : ExtPath Q) (h : p.mul q = some r) :
    Dp W r = Dp W p * FreeMod.single 1 q + kSign k p.deg • (FreeMod.single 1 p * Dp W q) := by
  obtain ⟨u, es, hv⟩ := p
  exact Dp_mul_aux W es u hv q r h

theorem D_single_mul (n : ℕ) (c : k) (p : ExtPath Q) (hp : p.deg = n) (y : GinzburgAlg Q k) :
    gDiff W (FreeMod.single c p * y) =
      gDiff W (FreeMod.single c p) * y + kSign k n • (FreeMod.single c p * gDiff W y) := by
  induction y using fm_induction with
  | h0 => simp [g_mul_zero, D_zero]
  | hs d q =>
    rw [single_mul_single, D_single, D_single, single_eq_smul d q, single_eq_smul c p]
    simp only [g_smul_mul, g_mul_smul, smul_smul]
    cases hm : p.mul q with
    | some r =>
      simp only [oS]
      rw [D_single, Dp_mul W p q r hm, hp]
      simp only [smul_add, smul_smul]
      congr 1 <;> congr 1 <;> ring
    | none =>
      have hne : p.tgt ≠ q.src := by
        intro h; obtain ⟨r, hr, _⟩ := mul_some h; rw [hm] at hr; cases hr
      have z1 : Dp W p * (FreeMod.single 1 q : GinzburgAlg Q k) = 0 := by
        rw [← Dp_end W p, g_mul_assoc, idem_mul_single, if_neg hne, g_mul_zero]
      have z2 : (FreeMod.single 1 p : GinzburgAlg Q k) * Dp W q = 0 := by
        rw [← Dp_start W q, ← g_mul_assoc, single_mul_idem, if_neg hne, g_zero_mul]
      simp only [oS, D_zero, z1, z2, smul_zero, add_zero]
  | hadd a b ha hb =>
    rw [g_mul_add, D_add, ha, hb, D_add, g_mul_add, g_mul_add, smul_add]; abel

theorem D_mul_homog (n : ℕ) (x y : GinzburgAlg Q k) (hx : IsHomog n x) :
    gDiff W (x * y) = gDiff W x * y + kSign k n • (x * gDiff W y) := by
  obtain ⟨l, rfl, hl⟩ := homog_filter _ x hx
  clear hx
  induction l with
  | nil => show gDiff W (0 * y) = gDiff W 0 * y + _ • (0 * _); simp [g_zero_mul, D_zero]
  | cons t l ih =>
    rw [ofList_cons, g_add_mul, D_add, D_add, g_add_mul, g_add_mul,
      D_single_mul W n t.1 t.2 (hl t List.mem_cons_self),
      ih (fun s hs => hl s (List.mem_cons_of_mem _ hs)), smul_add]
    abel

end GD

section DD
variable {Q : Quiver} {k : Type} [CommRing k]

theorem valid0_append (u : Fin Q.nV) (l₁ l₂ : List (Fin Q.nA)) :
    validDeg0Arrows Q u (l₁ ++ l₂) =
      (validDeg0Arrows Q u l₁ && validDeg0Arrows Q (deg0ArrowsTgt Q u l₁) l₂) := by
  induction l₁ generalizing u with
  | nil => simp [validDeg0Arrows, deg0ArrowsTgt]
  | cons a l ih => simp [validDeg0Arrows, deg0ArrowsTgt, ih, Bool.and_assoc]

theorem tgt0_append (u : Fin Q.nV) (l₁ l₂ : List (Fin Q.nA)) :
    deg0ArrowsTgt Q u (l₁ ++ l₂) = deg0ArrowsTgt Q (deg0ArrowsTgt Q u l₁) l₂ := by
  induction l₁ generalizing u with
  | nil => rfl
  | cons a l ih => simp [deg0ArrowsTgt, ih]

theorem ext_map_tgt (u : Fin Q.nV) (l : List (Fin Q.nA)) :
    extArrowsTgt Q u (l.map ExtArrow.orig) = deg0ArrowsTgt Q u l := by
  induction l generalizing u with
  | nil => rfl
  | cons a l ih => simp [extArrowsTgt, deg0ArrowsTgt, ExtArrow.tgt, ih]

theorem rot_valid (cy : CyclicPath Q) (r : ℕ) (hr : r < cy.path.arrows.length) :
    validDeg0Arrows Q (Q.tgt cy.path.arrows[r])
        (cy.path.arrows.drop (r + 1) ++ cy.path.arrows.take r) = true ∧
      deg0ArrowsTgt Q (Q.tgt cy.path.arrows[r])
        (cy.path.arrows.drop (r + 1) ++ cy.path.arrows.take r) = Q.src cy.path.arrows[r] := by
  have hL : cy.path.arrows = cy.path.arrows.take r ++
      (cy.path.arrows[r] :: cy.path.arrows.drop (r + 1)) := by
    rw [← List.drop_eq_getElem_cons hr, List.take_append_drop]
  have hv := cy.path.valid
  have hc : deg0ArrowsTgt Q cy.path.src cy.path.arrows = cy.path.src := cy.closed
  generalize cy.path.arrows[r] = x at hL ⊢
  generalize cy.path.arrows.take r = T at hL ⊢
  generalize cy.path.arrows.drop (r + 1) = D at hL ⊢
  generalize cy.path.src = s at hv hc
  rw [hL] at hv hc
  rw [valid0_append] at hv
  simp only [validDeg0Arrows, Bool.and_eq_true, beq_iff_eq] at hv
  rw [tgt0_append] at hc
  simp only [deg0ArrowsTgt] at hc
  obtain ⟨h1, h2, h3⟩ := hv
  refine ⟨?_, ?_⟩
  · rw [valid0_append, h3, hc, h1]; rfl
  · rw [tgt0_append, hc, h2]

/-- the cyclic derivative term function, as in the statement. -/
def fTerm (cy : CyclicPath Q) (a : Fin Q.nA) (r : Fin cy.path.arrows.length) : Option (ExtPath Q) :=
  let arr := cy.path.arrows[r.val]'(r.isLt)
  if arr = a then
    let rot := cy.path.arrows.drop (r.val + 1) ++ cy.path.arrows.take r.val
    if hv : validDeg0Arrows Q (Q.tgt a) rot = true then
      some (Deg0Path.toExt ⟨Q.tgt a, rot, hv⟩)
    else none
  else none

theorem cdtl_eq (cy : CyclicPath Q) (a : Fin Q.nA) :
    cyclicDerivTermList Q cy a = (List.finRange cy.path.arrows.length).filterMap (fTerm cy a) := rfl

def pathOf (v : Fin Q.nV) (A : List (ExtArrow Q)) : GinzburgAlg Q k :=
  if h : validExtArrows Q v A = true then FreeMod.single 1 ⟨v, A, h⟩ else 0

theorem single_eq_pathOf (p : ExtPath Q) :
    (FreeMod.single 1 p : GinzburgAlg Q k) = pathOf p.src p.arrows := by
  unfold pathOf; rw [dif_pos p.valid]

theorem pathOf_cond (u v : Fin Q.nV) (A : List (ExtArrow Q)) (hA : A ≠ [])
    (hu : validExtArrows Q u A = true) :
    (if u = v then (pathOf u A : GinzburgAlg Q k) else 0) = pathOf v A := by
  split_ifs with h
  · subst h; rfl
  · unfold pathOf
    rw [dif_neg]
    intro hv
    cases A with
    | nil => exact hA rfl
    | cons e A' => exact h ((valid_cons hu).1.symm.trans (valid_cons hv).1)

def gRot (cy : CyclicPath Q) (v : Fin Q.nV) (j : ℕ) : GinzburgAlg Q k :=
  pathOf v ((cy.path.arrows.rotate j).map ExtArrow.orig)

def Aa (a : Fin Q.nA) : GinzburgAlg Q k := FreeMod.single 1 (ExtPath.ofArrow (.orig a))

theorem fTerm_self (cy : CyclicPath Q) (r : Fin cy.path.arrows.length)
    (hv : validDeg0Arrows Q (Q.tgt cy.path.arrows[r.val])
        (cy.path.arrows.drop (r.val + 1) ++ cy.path.arrows.take r.val) = true) :
    fTerm cy cy.path.arrows[r.val] r =
      some (Deg0Path.toExt ⟨Q.tgt cy.path.arrows[r.val], _, hv⟩) := by
  unfold fTerm; simp only; rw [if_pos trivial, dif_pos hv]

theorem L1 (cy : CyclicPath Q) (v : Fin Q.nV) (r : Fin cy.path.arrows.length) :
    (if Q.src cy.path.arrows[r.val] = v then
      Aa cy.path.arrows[r.val] * (oS 1 (fTerm cy cy.path.arrows[r.val] r) *
        gIdem Q k (Q.src cy.path.arrows[r.val])) else 0) = gRot cy v r.val := by
  obtain ⟨hv, ht⟩ := rot_valid cy r.val r.isLt
  rw [fTerm_self cy r hv]
  simp only [oS]
  have hρt : (Deg0Path.toExt ⟨Q.tgt cy.path.arrows[r.val], _, hv⟩ : ExtPath Q).tgt =
      Q.src cy.path.arrows[r.val] := by
    simp only [ExtPath.tgt, Deg0Path.toExt]; rw [ext_map_tgt]; exact ht
  rw [single_mul_idem, if_pos hρt, Aa, single_mul_single, one_mul]
  obtain ⟨π, hπ, hπ1, hπ2⟩ := mul_some (p := ExtPath.ofArrow (ExtArrow.orig cy.path.arrows[r.val]))
    (q := Deg0Path.toExt ⟨Q.tgt cy.path.arrows[r.val], _, hv⟩) rfl
  rw [hπ]
  simp only [oS]
  rw [single_eq_pathOf]
  have hπs : π.src = Q.src cy.path.arrows[r.val] := hπ1
  have hA : π.arrows ≠ [] := by rw [hπ2]; simp [ExtPath.ofArrow]
  rw [hπs, pathOf_cond _ v π.arrows hA (by rw [← hπs]; exact π.valid), gRot, hπ2]
  congr 1
  rw [List.rotate_eq_drop_append_take (le_of_lt r.isLt), List.drop_eq_getElem_cons r.isLt]
  simp only [ExtPath.ofArrow, Deg0Path.toExt, List.cons_append, List.map_cons, List.map_append,
    List.nil_append]

theorem R1 (cy : CyclicPath Q) (v : Fin Q.nV) (r : Fin cy.path.arrows.length) :
    (if Q.tgt cy.path.arrows[r.val] = v then
      oS (1 : k) (fTerm cy cy.path.arrows[r.val] r) * Aa cy.path.arrows[r.val] else 0) =
      gRot cy v (r.val + 1) := by
  obtain ⟨hv, ht⟩ := rot_valid cy r.val r.isLt
  rw [fTerm_self cy r hv]
  simp only [oS]
  have hρt : (Deg0Path.toExt ⟨Q.tgt cy.path.arrows[r.val], _, hv⟩ : ExtPath Q).tgt =
      Q.src cy.path.arrows[r.val] := by
    simp only [ExtPath.tgt, Deg0Path.toExt]; rw [ext_map_tgt]; exact ht
  rw [Aa, single_mul_single, one_mul]
  obtain ⟨π, hπ, hπ1, hπ2⟩ := mul_some (q := ExtPath.ofArrow (ExtArrow.orig cy.path.arrows[r.val]))
    (p := Deg0Path.toExt ⟨Q.tgt cy.path.arrows[r.val], _, hv⟩) hρt
  rw [hπ]
  simp only [oS]
  rw [single_eq_pathOf]
  have hπs : π.src = Q.tgt cy.path.arrows[r.val] := hπ1
  have hA : π.arrows ≠ [] := by rw [hπ2]; simp [ExtPath.ofArrow]
  rw [hπs, pathOf_cond _ v π.arrows hA (by rw [← hπs]; exact π.valid), gRot, hπ2]
  congr 1
  rw [List.rotate_eq_drop_append_take (Nat.succ_le_of_lt r.isLt), List.take_add_one,
    List.getElem?_eq_getElem r.isLt]
  simp only [ExtPath.ofArrow, Deg0Path.toExt, Option.toList_some, List.map_append, List.map_cons,
    List.map_nil, List.append_assoc]

theorem rot_sum (cy : CyclicPath Q) (v : Fin Q.nV) :
    ∑ r : Fin cy.path.arrows.length, (gRot cy v r.val : GinzburgAlg Q k) =
      ∑ r : Fin cy.path.arrows.length, gRot cy v (r.val + 1) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (gRot cy v j : GinzburgAlg Q k)),
    Fin.sum_univ_eq_sum_range (fun j => (gRot cy v (j + 1) : GinzburgAlg Q k))]
  have h0 : (gRot cy v cy.path.arrows.length : GinzburgAlg Q k) = gRot cy v 0 := by
    simp [gRot, List.rotate_length]
  have e1 := Finset.sum_range_succ (fun j => (gRot cy v j : GinzburgAlg Q k)) cy.path.arrows.length
  have e2 := Finset.sum_range_succ' (fun j => (gRot cy v j : GinzburgAlg Q k)) cy.path.arrows.length
  rw [e1, h0] at e2
  exact (add_right_cancel e2)

theorem ofList_filterMap1 {β : Type} (l : List β) (f : β → Option (ExtPath Q)) :
    (FreeMod.ofList ((l.filterMap f).map fun p => ((1 : k), p)) : GinzburgAlg Q k) =
      (l.map fun b => oS 1 (f b)).sum := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.filterMap_cons]
    cases h : f b with
    | none => simp [ih, oS, h]
    | some p => rw [List.map_cons, ofList_cons, ih]; simp [oS, h]

def delta (cy : CyclicPath Q) (a : Fin Q.nA) : GinzburgAlg Q k :=
  FreeMod.ofList ((cyclicDerivTermList Q cy a).map fun p => ((1 : k), p))

theorem delta_eq (cy : CyclicPath Q) (a : Fin Q.nA) :
    (delta cy a : GinzburgAlg Q k) = ∑ r, oS 1 (fTerm cy a r) := by
  rw [delta, cdtl_eq, ofList_filterMap1, Fin.sum_univ_def]

theorem ite_sum' {ι : Type} (s : Finset ι) (P : Prop) [Decidable P] (f : ι → GinzburgAlg Q k) :
    (if P then ∑ i ∈ s, f i else 0) = ∑ i ∈ s, if P then f i else 0 := by
  split_ifs <;> simp

theorem fTerm_ne (cy : CyclicPath Q) (b : Fin Q.nA) (r : Fin cy.path.arrows.length)
    (h : b ≠ cy.path.arrows[r.val]) : fTerm cy b r = none := by
  unfold fTerm; simp only; rw [if_neg (Ne.symm h)]

theorem star (cy : CyclicPath Q) (v : Fin Q.nV) :
    (∑ a : Fin Q.nA, if Q.src a = v then
        Aa a * ((delta cy a : GinzburgAlg Q k) * gIdem Q k (Q.src a)) else 0) =
      ∑ a : Fin Q.nA, if Q.tgt a = v then (delta cy a : GinzburgAlg Q k) * Aa a else 0 := by
  simp only [delta_eq, g_sum_mul, g_mul_sum, ite_sum']
  rw [Finset.sum_comm, Finset.sum_comm (f := fun a r => if Q.tgt a = v then _ else _)]
  have hL : ∀ r : Fin cy.path.arrows.length, (∑ a : Fin Q.nA, if Q.src a = v then
      Aa a * (oS 1 (fTerm cy a r) * gIdem Q k (Q.src a)) else 0) = (gRot cy v r.val : GinzburgAlg Q k) := by
    intro r
    rw [Finset.sum_eq_single cy.path.arrows[r.val], L1]
    · intro b _ hb; rw [fTerm_ne cy b r hb]; simp [oS, g_zero_mul, g_mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hR : ∀ r : Fin cy.path.arrows.length, (∑ a : Fin Q.nA, if Q.tgt a = v then
      oS 1 (fTerm cy a r) * Aa a else 0) = (gRot cy v (r.val + 1) : GinzburgAlg Q k) := by
    intro r
    rw [Finset.sum_eq_single cy.path.arrows[r.val], R1]
    · intro b _ hb; rw [fTerm_ne cy b r hb]; simp [oS, g_zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [hL, hR]
  exact rot_sum cy v

theorem dA_rev_cons (c : k) (cy : CyclicPath Q) (W' : Potential Q k) (a : Fin Q.nA) :
    dA ((c, cy) :: W') (.rev a) = c • delta cy a + dA W' (.rev a) := by
  show FreeMod.ofList (cyclicDerivList ((c, cy) :: W') a) = _
  simp only [cyclicDerivList, List.flatMap_cons]
  rw [ofList_append]
  congr 1
  rw [delta, ← ofList_map_smul]
  simp [List.map_map, Function.comp_def]

theorem KC (v : Fin Q.nV) (W' : Potential Q k) :
    (∑ a : Fin Q.nA, if Q.src a = v then
        Aa a * (dA W' (.rev a) * gIdem Q k (Q.src a)) else 0) =
      ∑ a : Fin Q.nA, if Q.tgt a = v then dA W' (.rev a) * Aa a else 0 := by
  induction W' with
  | nil =>
    have : ∀ a : Fin Q.nA, dA ([] : Potential Q k) (.rev a) = 0 := fun a => rfl
    simp [this, g_zero_mul, g_mul_zero]
  | cons t W' ih =>
    obtain ⟨c, cy⟩ := t
    simp only [dA_rev_cons]
    have e1 : ∀ a : Fin Q.nA, (if Q.src a = v then
        Aa a * ((c • delta cy a + dA W' (.rev a)) * gIdem Q k (Q.src a)) else 0) =
        c • (if Q.src a = v then Aa a * (delta cy a * gIdem Q k (Q.src a)) else 0) +
        (if Q.src a = v then Aa a * (dA W' (.rev a) * gIdem Q k (Q.src a)) else 0) := by
      intro a; split_ifs
      · rw [g_add_mul, g_mul_add, g_smul_mul, g_mul_smul]
      · simp
    have e2 : ∀ a : Fin Q.nA, (if Q.tgt a = v then
        (c • delta cy a + dA W' (.rev a)) * Aa a else 0) =
        c • (if Q.tgt a = v then delta cy a * Aa a else 0) +
        (if Q.tgt a = v then dA W' (.rev a) * Aa a else 0) := by
      intro a; split_ifs
      · rw [g_add_mul, g_smul_mul]
      · simp
    simp only [e1, e2, Finset.sum_add_distrib, ← Finset.smul_sum, ih, star]

theorem oT_def : True := trivial

theorem D_listSum (W : Potential Q k) (l : List (GinzburgAlg Q k)) :
    gDiff W l.sum = (l.map (gDiff W)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [D_add, ih]

theorem ofList_filterMapT {β : Type} (l : List β) (f : β → Option (k × ExtPath Q)) :
    (FreeMod.ofList (l.filterMap f) : GinzburgAlg Q k) =
      (l.map fun b => (match f b with | none => 0 | some t => FreeMod.single t.1 t.2)).sum := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.filterMap_cons]
    cases h : f b with
    | none => simp [ih, h]
    | some p => rw [ofList_cons, ih]; simp [h]

theorem dA_loop_closed (W : Potential Q k) (v : Fin Q.nV) : gDiff W (dA W (.loop v)) = 0 := by
  show gDiff W (FreeMod.ofList (_ ++ _)) = 0
  rw [ofList_append, D_add, ofList_filterMapT, ofList_filterMapT, D_listSum, D_listSum,
    List.map_map, List.map_map, ← Fin.sum_univ_def, ← Fin.sum_univ_def]
  have hp : ∀ a : Fin Q.nA, (gDiff W ∘ fun b => match (if h : Q.src b = v then
      some ((1 : k), (⟨v, [.orig b, .rev b], by
        simp [validExtArrows, ExtArrow.src, ExtArrow.tgt, h]⟩ : ExtPath Q)) else none) with
        | none => 0 | some t => FreeMod.single t.1 t.2) a =
      if Q.src a = v then Aa a * (dA W (.rev a) * gIdem Q k (Q.src a)) else 0 := by
    intro a
    simp only [Function.comp_apply]
    split_ifs with h
    · rw [D_single, one_smul]
      show Dl W v [.orig a, .rev a] _ = _
      show (0 : GinzburgAlg Q k) * FreeMod.single 1 ⟨Q.tgt a, [.rev a], by
          simp [validExtArrows, ExtArrow.src, ExtArrow.tgt]⟩ +
        kSign k 0 • (Aa a * (dA W (.rev a) * gIdem Q k (Q.src a) +
          kSign k 1 • (FreeMod.single 1 (ExtPath.ofArrow (.rev a)) * 0))) = _
      have hk0 : kSign k 0 = 1 := by simp [kSign]
      rw [g_mul_zero, smul_zero, add_zero, g_zero_mul, zero_add, hk0, one_smul]
    · rfl
  have hn : ∀ a : Fin Q.nA, (gDiff W ∘ fun b => match (if h : Q.tgt b = v then
      some ((-1 : k), (⟨v, [.rev b, .orig b], by
        simp [validExtArrows, ExtArrow.src, ExtArrow.tgt, h]⟩ : ExtPath Q)) else none) with
        | none => 0 | some t => FreeMod.single t.1 t.2) a =
      -(if Q.tgt a = v then dA W (.rev a) * Aa a else 0) := by
    intro a
    simp only [Function.comp_apply]
    split_ifs with h
    · rw [D_single, neg_one_smul]
      congr 1
      show Dl W v [.rev a, .orig a] _ = _
      show dA W (.rev a) * Aa a + kSign k 1 • (FreeMod.single 1 (ExtPath.ofArrow (.rev a)) *
        ((0 : GinzburgAlg Q k) * FreeMod.single 1 ⟨Q.tgt a, [], rfl⟩ + kSign k 0 • (Aa a * 0))) = _
      rw [g_mul_zero, smul_zero, add_zero, g_zero_mul, g_mul_zero, smul_zero, add_zero]
    · simp; rfl
  simp only [hp, hn, Finset.sum_neg_distrib, KC]
  abel

theorem DD_Dl (W : Potential Q k) :
    ∀ (es : List (ExtArrow Q)) (u : Fin Q.nV) (hv), gDiff W (Dl W u es hv) = 0 := by
  intro es
  induction es with
  | nil => intro u hv; rfl
  | cons e es ih =>
    intro u hv
    obtain ⟨he, h2⟩ := valid_cons hv
    rw [Dl_cons W u e es hv h2, D_add, D_smul]
    have hE : (ExtPath.ofArrow e).deg = e.deg := by simp [ExtPath.deg, ExtPath.ofArrow]
    rw [D_single_mul W e.deg 1 (ExtPath.ofArrow e) hE, ih, g_mul_zero, smul_zero, add_zero,
      D_single, one_smul]
    have hDE : Dp W (ExtPath.ofArrow e) = dA W e * gIdem Q k e.tgt := by
      show dA W e * FreeMod.single 1 ⟨e.tgt, [], rfl⟩ +
        kSign k e.deg • (FreeMod.single 1 (ExtPath.ofArrow e) * 0) = _
      rw [g_mul_zero, smul_zero, add_zero]; rfl
    rw [hDE, g_mul_assoc, Dl_start]
    cases e with
    | orig a =>
      show gDiff W (0 * _) + _ • (0 * _) = 0
      simp [g_zero_mul, D_zero]
    | rev a =>
      have hh : IsHomog 0 (dA W (.rev a)) := isHomog_ofList 0 _ (fun t ht => by
        have := dArrowList_deg W _ t ht; simp [ExtArrow.deg] at this; omega)
      rw [D_mul_homog W 0 _ _ hh, D_homog0 W _ hh, g_zero_mul, zero_add, D_single, one_smul]
      simp only [Dp]
      simp [kSign, ExtArrow.deg]
    | loop v =>
      have hh : IsHomog 1 (dA W (.loop v)) := isHomog_ofList 1 _ (fun t ht => by
        have := dArrowList_deg W _ t ht; simp [ExtArrow.deg] at this; omega)
      rw [D_mul_homog W 1 _ _ hh, dA_loop_closed, g_zero_mul, zero_add, D_single, one_smul]
      simp only [Dp]
      simp [kSign, ExtArrow.deg]

theorem DD (W : Potential Q k) (x : GinzburgAlg Q k) : gDiff W (gDiff W x) = 0 := by
  induction x using fm_induction with
  | h0 => rfl
  | hs c p => rw [D_single, D_smul]; show c • gDiff W (Dl W _ _ _) = 0; rw [DD_Dl, smul_zero]
  | hadd a b ha hb => rw [D_add, D_add, ha, hb, add_zero]

end DD

section D0
variable {Q : Quiver} {k : Type} [CommRing k]

theorem dp_ext {p q : Deg0Path Q} (h1 : p.src = q.src) (h2 : p.arrows = q.arrows) : p = q := by
  cases p; cases q; cases h1; cases h2; rfl

theorem d0mul_eq_some {p q r : Deg0Path Q} :
    p.mul q = some r ↔ p.tgt = q.src ∧ r.src = p.src ∧ r.arrows = p.arrows ++ q.arrows := by
  constructor
  · intro hm
    unfold Deg0Path.mul at hm
    split_ifs at hm with h
    cases hm
    exact ⟨h, rfl, rfl⟩
  · rintro ⟨h, h1, h2⟩
    unfold Deg0Path.mul
    rw [dif_pos h]
    exact congrArg some (dp_ext h1.symm h2.symm)

theorem d0mul_none {p q : Deg0Path Q} (h : p.tgt ≠ q.src) : p.mul q = none := by
  unfold Deg0Path.mul; rw [dif_neg h]

def oS0 (c : k) : Option (Deg0Path Q) → Deg0Alg Q k
  | none => 0
  | some r => FreeMod.single c r

theorem d0_single_mul_single (c d : k) (p q : Deg0Path Q) :
    d0Mul (FreeMod.single c p : Deg0Alg Q k) (FreeMod.single d q) = oS0 (c * d) (p.mul q) := by
  show FreeMod.ofList (listFlatMap _ [(c, p)]) = _
  cases h : p.mul q with
  | none => simp [listFlatMap, h]; rfl
  | some r => simp [listFlatMap, h]; rfl

theorem d0_add_mul (x x' y : Deg0Alg Q k) : d0Mul (x + x') y = d0Mul x y + d0Mul x' y := by
  refine Quot.inductionOn x fun l₁ => Quot.inductionOn x' fun l₁' => Quot.inductionOn y fun l₂ => ?_
  show FreeMod.ofList (listFlatMap _ (l₁ ++ l₁')) = FreeMod.ofList (listFlatMap _ l₁ ++ listFlatMap _ l₁')
  simp [listFlatMap, List.flatMap_append]

theorem d0_zero_mul (y : Deg0Alg Q k) : d0Mul (0 : Deg0Alg Q k) y = 0 := by
  refine Quot.inductionOn y fun l₂ => ?_; rfl

theorem d0_single_mul_add (c : k) (p : Deg0Path Q) (y y' : Deg0Alg Q k) :
    d0Mul (FreeMod.single c p) (y + y') = d0Mul (FreeMod.single c p) y + d0Mul (FreeMod.single c p) y' := by
  refine Quot.inductionOn y fun l₂ => Quot.inductionOn y' fun l₂' => ?_
  show FreeMod.ofList (listFlatMap _ [(c, p)]) =
    FreeMod.ofList (listFlatMap _ [(c, p)] ++ listFlatMap _ [(c, p)])
  simp [listFlatMap, List.filterMap_append]

theorem d0_mul_zero (x : Deg0Alg Q k) : d0Mul x (0 : Deg0Alg Q k) = 0 := by
  induction x using fm_induction with
  | h0 => exact d0_zero_mul 0
  | hs c p => rfl
  | hadd a b ha hb => rw [d0_add_mul, ha, hb, add_zero]

theorem d0_nil_mul (u : Fin Q.nV) (q : Deg0Path Q) :
    (Deg0Path.nil u).mul q = if u = q.src then some q else none := by
  split_ifs with h
  · exact d0mul_eq_some.mpr ⟨h, h.symm, rfl⟩
  · exact d0mul_none h

theorem d0_mul_nil (p : Deg0Path Q) (v : Fin Q.nV) :
    p.mul (Deg0Path.nil v) = if p.tgt = v then some p else none := by
  split_ifs with h
  · exact d0mul_eq_some.mpr ⟨h, rfl, by simp [Deg0Path.nil]⟩
  · exact d0mul_none h

theorem nil_eq_iff (u v : Fin Q.nV) : (Deg0Path.nil u : Deg0Path Q) = Deg0Path.nil v ↔ u = v := by
  constructor
  · intro h; exact congrArg Deg0Path.src h
  · rintro rfl; rfl

theorem mul_eq_nil (p q : Deg0Path Q) (v : Fin Q.nV) :
    p.mul q = some (Deg0Path.nil v) ↔ p = Deg0Path.nil v ∧ q = Deg0Path.nil v := by
  constructor
  · intro h
    obtain ⟨h0, h1, h2⟩ := d0mul_eq_some.mp h
    have ha : p.arrows = [] ∧ q.arrows = [] := by
      simpa [Deg0Path.nil, eq_comm] using h2
    have hpt : p.tgt = p.src := by show deg0ArrowsTgt Q p.src p.arrows = _; rw [ha.1]; rfl
    refine ⟨dp_ext h1.symm ha.1, dp_ext ?_ ha.2⟩
    rw [← h0, hpt, ← h1]
  · rintro ⟨rfl, rfl⟩
    rw [d0_nil_mul, if_pos (show v = (Deg0Path.nil v : Deg0Path Q).src from rfl)]

theorem coeff_nil_mul (x y : Deg0Alg Q k) (v : Fin Q.nV) :
    FreeMod.coeff (d0Mul x y) (Deg0Path.nil v) =
      FreeMod.coeff x (Deg0Path.nil v) * FreeMod.coeff y (Deg0Path.nil v) := by
  induction x using fm_induction with
  | h0 => rw [d0_zero_mul]; simp
  | hs c p =>
    induction y using fm_induction with
    | h0 => rw [d0_mul_zero]; simp
    | hs d q =>
      rw [d0_single_mul_single, coeff_single, coeff_single]
      by_cases hp : p = Deg0Path.nil v <;> by_cases hq : q = Deg0Path.nil v
      · have : p.mul q = some (Deg0Path.nil v) := (mul_eq_nil p q v).mpr ⟨hp, hq⟩
        rw [this]; simp [oS0, hp, hq]
      all_goals
        cases hm : p.mul q with
        | none => simp [oS0, hp, hq]
        | some r =>
          simp only [oS0, coeff_single]
          split_ifs with hr
          · subst hr; have := (mul_eq_nil p q v).mp hm; tauto
          all_goals simp
    | hadd a b ha hb => rw [d0_single_mul_add, coeff_add, ha, hb, coeff_add, mul_add]
  | hadd a b ha hb => rw [d0_add_mul, coeff_add, ha, hb, coeff_add, add_mul]

end D0

section HH
variable {Q : Quiver} {k : Type} [CommRing k] {W : Potential Q k}

instance : Add (HH0 Q W) := ⟨hh0Add⟩
instance : Zero (HH0 Q W) := ⟨hh0Zero⟩
instance : Neg (HH0 Q W) := ⟨hh0Neg⟩
instance : SMul k (HH0 Q W) := ⟨hh0Smul⟩

theorem hh_add (x y : Deg0Alg Q k) : (hh0Mk x : HH0 Q W) + hh0Mk y = hh0Mk (x + y) := rfl
theorem hh_zero : (0 : HH0 Q W) = hh0Mk 0 := rfl
theorem hh_neg (x : Deg0Alg Q k) : -(hh0Mk x : HH0 Q W) = hh0Mk (-x) := rfl
theorem hh_smul (r : k) (x : Deg0Alg Q k) : r • (hh0Mk x : HH0 Q W) = hh0Mk (r • x) := rfl

instance : AddCommGroup (HH0 Q W) where
  add_assoc a b c := by
    refine Quot.inductionOn a fun x => Quot.inductionOn b fun y => Quot.inductionOn c fun z => ?_
    show hh0Mk (x + y + z) = hh0Mk (x + (y + z)); rw [add_assoc]
  zero_add a := by
    refine Quot.inductionOn a fun x => ?_
    show hh0Mk (0 + x) = hh0Mk x; rw [zero_add]
  add_zero a := by
    refine Quot.inductionOn a fun x => ?_
    show hh0Mk (x + 0) = hh0Mk x; rw [add_zero]
  add_comm a b := by
    refine Quot.inductionOn a fun x => Quot.inductionOn b fun y => ?_
    show hh0Mk (x + y) = hh0Mk (y + x); rw [add_comm]
  neg_add_cancel a := by
    refine Quot.inductionOn a fun x => ?_
    show hh0Mk (-x + x) = hh0Mk 0; rw [neg_add_cancel]
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem hh_sub_def (a b : HH0 Q W) : hh0Sub a b = a - b := rfl
theorem hh_add_def (a b : HH0 Q W) : hh0Add a b = a + b := rfl
theorem hh_neg_def (a : HH0 Q W) : hh0Neg a = -a := rfl
theorem hh_zero_def : (hh0Zero : HH0 Q W) = 0 := rfl
theorem hh_smul_def (r : k) (a : HH0 Q W) : hh0Smul r a = r • a := rfl

theorem hh_smul_add (r : k) (a b : HH0 Q W) : r • (a + b) = r • a + r • b := by
  refine Quot.inductionOn a fun x => Quot.inductionOn b fun y => ?_
  show hh0Mk (r • (x + y)) = hh0Mk (r • x + r • y); rw [smul_add]
theorem hh_smul_zero (r : k) : r • (0 : HH0 Q W) = 0 := by
  show hh0Mk (r • (0 : Deg0Alg Q k)) = hh0Mk 0; rw [smul_zero]
theorem hh_one_smul (a : HH0 Q W) : (1 : k) • a = a := by
  refine Quot.inductionOn a fun x => ?_
  show hh0Mk ((1 : k) • x) = hh0Mk x; rw [one_smul]
theorem hh_neg_smul (r : k) (a : HH0 Q W) : (-r) • a = -(r • a) := by
  refine Quot.inductionOn a fun x => ?_
  show hh0Mk ((-r) • x) = hh0Mk (-(r • x)); rw [neg_smul]

def hhHom : Deg0Alg Q k →+ HH0 Q W where
  toFun := hh0Mk
  map_zero' := rfl
  map_add' _ _ := rfl

theorem hh_sum {ι : Type} (s : Finset ι) (f : ι → Deg0Alg Q k) :
    (hh0Mk (∑ i ∈ s, f i) : HH0 Q W) = ∑ i ∈ s, hh0Mk (f i) :=
  map_sum (hhHom (W := W)) f s

theorem hh_comm (x y : Deg0Alg Q k) : (hh0Mk (d0Mul x y) : HH0 Q W) = hh0Mk (d0Mul y x) :=
  Quot.sound (HH0Rel.comm x y)

theorem hhListSum_eq (l : List (HH0 Q W)) : hh0ListSum l = l.sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [hh0ListSum, ih, hh_add_def]

/-- vanishing of a non-closed path (scaled). -/
theorem hh_noncyclic (c : k) (p : Deg0Path Q) (hp : p.src ≠ p.tgt) :
    (hh0Mk (FreeMod.single c p) : HH0 Q W) = 0 := by
  have e1 : (FreeMod.single c p : Deg0Alg Q k) = d0Mul (d0Idem Q k p.src) (FreeMod.single c p) := by
    rw [d0Idem, d0_single_mul_single, d0_nil_mul, if_pos rfl, one_mul]; rfl
  have e2 : d0Mul (FreeMod.single c p) (d0Idem Q k p.src) = (0 : Deg0Alg Q k) := by
    rw [d0Idem, d0_single_mul_single, d0_mul_nil, if_neg (Ne.symm hp)]; rfl
  rw [e1, hh_comm, e2]; rfl

end HH

section P2
variable {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)

theorem hhrel_jac {x y : Deg0Alg Q k} (h : HH0Rel W x y) :
    JacCocentreRel W (jacMk x) (jacMk y) := by
  induction h with
  | refl x => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | add _ _ ih1 ih2 => exact .add ih1 ih2
  | smul r _ ih => exact .smul r ih
  | comm x y => exact .comm x y
  | imD1 hx =>
    rename_i x
    have : (jacMk x : JacAlg Q W) = jacMk FreeMod.zero := Quot.sound (by
      show InImD1 W (FreeMod.sub x FreeMod.zero)
      rw [sub_def, zero_def, sub_zero]; exact hx)
    rw [this]; exact .refl _

def fMap : HH0 Q W → JacCocentre Q W :=
  Quot.lift (fun x => Quot.mk (JacCocentreRel W) (jacMk x)) (fun _ _ h => Quot.sound (hhrel_jac W h))

def gJ : JacAlg Q W → HH0 Q W :=
  Quot.lift (fun x => hh0Mk x) (fun x y h => by
    have := HH0Rel.add (HH0Rel.imD1 (W := W) h) (HH0Rel.refl y)
    rw [add_def, add_def, sub_def, zero_def, sub_add_cancel, zero_add] at this
    exact Quot.sound this)

theorem gJ_mk (x : Deg0Alg Q k) : gJ W (jacMk x) = hh0Mk x := rfl

def gMap : JacCocentre Q W → HH0 Q W :=
  Quot.lift (gJ W) (fun a b h => by
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | add _ _ ih1 ih2 =>
      rename_i x₁ y₁ x₂ y₂ _ _
      rw [gJ_mk, gJ_mk] at ih1 ih2 ⊢
      rw [add_def, add_def, ← hh_add, ← hh_add, ih1, ih2]
    | smul r _ ih =>
      rename_i x y _
      rw [gJ_mk, gJ_mk] at ih ⊢
      rw [smul_def, smul_def, ← hh_smul, ← hh_smul, ih]
    | comm x y => exact Quot.sound (HH0Rel.comm x y))

theorem part2a : ∃ (f : HH0 Q W → JacCocentre Q W) (g : JacCocentre Q W → HH0 Q W),
    (∀ x : Deg0Alg Q k, f (hh0Mk x) = Quot.mk (JacCocentreRel W) (jacMk x)) ∧
    (∀ a : HH0 Q W, g (f a) = a) ∧ (∀ b : JacCocentre Q W, f (g b) = b) := by
  refine ⟨fMap W, gMap W, fun x => rfl, fun a => ?_, fun b => ?_⟩
  · exact Quot.inductionOn a fun x => rfl
  · exact Quot.inductionOn b fun j => Quot.inductionOn j fun x => rfl

end P2

section P2d
variable {Q : Quiver} {k : Type} [CommRing k]

theorem toExt_inj {p q : Deg0Path Q} (h : p.toExt = q.toExt) : p = q := by
  have h1 : p.src = q.src := congrArg ExtPath.src h
  have h2 : p.arrows.map ExtArrow.orig = q.arrows.map ExtArrow.orig := congrArg ExtPath.arrows h
  exact dp_ext h1 ((List.map_injective_iff.mpr (fun a b h => ExtArrow.orig.inj h)) h2)

theorem embed_add (x y : Deg0Alg Q k) : embedDeg0 (x + y) = embedDeg0 x + embedDeg0 y := by
  refine Quot.inductionOn x fun l₁ => Quot.inductionOn y fun l₂ => ?_
  show FreeMod.ofList (listFlatMap _ (l₁ ++ l₂)) = FreeMod.ofList (listFlatMap _ l₁ ++ listFlatMap _ l₂)
  simp [listFlatMap, List.flatMap_append]

theorem coeff_embed (x : Deg0Alg Q k) (p : Deg0Path Q) :
    FreeMod.coeff (embedDeg0 x) p.toExt = FreeMod.coeff x p := by
  induction x using fm_induction with
  | h0 => rfl
  | hs c q =>
    show listCoeff (listFlatMap _ [(c, q)]) _ = _
    simp only [listFlatMap, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons,
      List.map_nil, mul_one]
    rw [coeff_single]
    simp only [listCoeff, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    by_cases h : q = p
    · subst h; simp
    · rw [if_neg h, if_neg (fun h' => h (toExt_inj h'))]
  | hadd a b ha hb => rw [embed_add, coeff_add, coeff_add, ha, hb]

theorem dArrowList_nil_ne (e : ExtArrow Q) : ∀ t ∈ dArrowList ([] : Potential Q k) e, t.2.arrows ≠ [] := by
  intro t ht
  cases e with
  | orig a => simp [dArrowList] at ht
  | rev a => simp [dArrowList, cyclicDerivList] at ht
  | loop v =>
    simp only [dArrowList, List.mem_append, List.mem_filterMap] at ht
    rcases ht with ⟨a, _, ha⟩ | ⟨a, _, ha⟩ <;> split_ifs at ha with h <;> cases ha <;> simp

theorem dArrowsList_nil_ne (u : Fin Q.nV) (es : List (ExtArrow Q)) (hv) :
    ∀ t ∈ dArrowsList ([] : Potential Q k) u es hv, t.2.arrows ≠ [] := by
  induction es generalizing u with
  | nil => intro t ht; simp [dArrowsList] at ht
  | cons e es ih =>
    intro t ht
    simp only [dArrowsList, List.mem_append, List.mem_map] at ht
    rcases ht with ht | ⟨t', ht', rfl⟩
    · obtain ⟨a, ha, b, _, hab⟩ := mem_gMulList ht
      have := dArrowList_nil_ne e a ha
      rw [(mul_eq_some.mp hab).2.2]; simp [this]
    · obtain ⟨a, ha, b, _, hab⟩ := mem_gMulList ht'
      simp only [List.mem_singleton] at ha; subst ha
      show t'.2.arrows ≠ []
      rw [(mul_eq_some.mp hab).2.2]; simp [ExtPath.ofArrow]

theorem listCoeff_zero_of {α : Type} [DecidableEq α] (l : List (k × α)) (a : α) (h : ∀ t ∈ l, t.2 ≠ a) :
    listCoeff l a = 0 := by
  induction l with
  | nil => simp [listCoeff]
  | cons t l ih =>
    rw [listCoeff_cons, if_neg (h t List.mem_cons_self), ih (fun s hs => h s (List.mem_cons_of_mem _ hs)),
      zero_add]

theorem coeff_D_nil (y : GinzburgAlg Q k) (v : Fin Q.nV) :
    FreeMod.coeff (gDiff ([] : Potential Q k) y) (ExtPath.nil v) = 0 := by
  refine Quot.inductionOn y fun l => ?_
  show listCoeff (listFlatMap _ l) _ = 0
  apply listCoeff_zero_of
  intro t ht
  simp only [listFlatMap, List.mem_flatMap, List.mem_map] at ht
  obtain ⟨s, _, z, hz, rfl⟩ := ht
  have := dArrowsList_nil_ne _ _ _ z hz
  intro h; rw [h] at this; exact this rfl

def phiMap (W : Potential Q k) (hW : W = []) : HH0 Q W → (Fin Q.nV → k) :=
  Quot.lift (fun x v => FreeMod.coeff x (Deg0Path.nil v)) (fun x y h => by
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | add _ _ ih1 ih2 =>
      funext v; have h1 := congrFun ih1 v; have h2 := congrFun ih2 v
      simp only [add_def, coeff_add] at h1 h2 ⊢; rw [h1, h2]
    | smul r _ ih =>
      funext v; have h1 := congrFun ih v
      simp only [smul_def, coeff_smul] at h1 ⊢; rw [h1]
    | comm x y => funext v; simp only [coeff_nil_mul, mul_comm]
    | imD1 hx =>
      rename_i x
      subst hW
      funext v
      obtain ⟨y, _, he⟩ := hx
      have := coeff_embed x (Deg0Path.nil v)
      rw [he] at this
      have h2 := coeff_D_nil y v
      show FreeMod.coeff x (Deg0Path.nil v) = FreeMod.coeff (0 : Deg0Alg Q k) _
      rw [coeff_zero, ← this]; exact h2)

theorem phi_mk (W : Potential Q k) (hW : W = []) (x : Deg0Alg Q k) (v : Fin Q.nV) :
    phiMap W hW (hh0Mk x) v = FreeMod.coeff x (Deg0Path.nil v) := rfl

def coeffHom {α : Type} [DecidableEq α] (a : α) : FreeMod α k →+ k where
  toFun x := FreeMod.coeff x a
  map_zero' := coeff_zero a
  map_add' x y := coeff_add x y a

theorem coeff_sum {α ι : Type} [DecidableEq α] (s : Finset ι) (f : ι → FreeMod α k) (a : α) :
    FreeMod.coeff (∑ i ∈ s, f i) a = ∑ i ∈ s, FreeMod.coeff (f i) a :=
  map_sum (coeffHom a) f s

theorem single_add' {α : Type} [DecidableEq α] (a b : k) (p : α) :
    (FreeMod.single (a + b) p : FreeMod α k) = FreeMod.single a p + FreeMod.single b p :=
  fm_ext fun q => by simp only [coeff_single, coeff_add]; split_ifs <;> simp

theorem part2d (W : Potential Q k) (hA : IsAcyclic Q) (hW : W = []) :
    ∃ (Φ : HH0 Q W → (Fin Q.nV → k)) (Ψ : (Fin Q.nV → k) → HH0 Q W),
      (∀ a b : HH0 Q W, Φ (hh0Add a b) = fun v => Φ a v + Φ b v) ∧
      (∀ (r : k) (a : HH0 Q W), Φ (hh0Smul r a) = fun v => r * Φ a v) ∧
      (∀ v w : Fin Q.nV, Φ (hh0Mk (d0Idem Q k v)) w = if v = w then 1 else 0) ∧
      (∀ a : HH0 Q W, Ψ (Φ a) = a) ∧
      (∀ f : Fin Q.nV → k, Φ (Ψ f) = f) := by
  refine ⟨phiMap W hW, fun f => hh0Mk (∑ v, FreeMod.single (f v) (Deg0Path.nil v)), ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    refine Quot.inductionOn a fun x => Quot.inductionOn b fun y => ?_
    funext v; show FreeMod.coeff (x + y) _ = _; rw [coeff_add]; rfl
  · intro r a
    refine Quot.inductionOn a fun x => ?_
    funext v; show FreeMod.coeff (r • x) _ = _; rw [coeff_smul]; rfl
  · intro v w
    rw [phi_mk, d0Idem, coeff_single]
    simp only [nil_eq_iff]
  · intro a
    refine Quot.inductionOn a fun x => ?_
    show hh0Mk (∑ v, FreeMod.single (FreeMod.coeff x (Deg0Path.nil v)) (Deg0Path.nil v)) = hh0Mk x
    induction x using fm_induction with
    | h0 => simp [single_zero]
    | hs c p =>
      by_cases hp : p.arrows = []
      · have hpn : p = Deg0Path.nil p.src := dp_ext rfl hp
        rw [Finset.sum_eq_single p.src]
        · rw [coeff_single, if_pos hpn, ← hpn]
        · intro b _ hb
          rw [coeff_single, if_neg, single_zero]
          intro h; exact hb (by rw [h]; rfl)
        · intro h; exact absurd (Finset.mem_univ _) h
      · have hne : p.src ≠ p.tgt := fun h => hp (hA p h.symm)
        rw [hh_noncyclic c p hne]
        have : ∀ v, FreeMod.coeff (FreeMod.single c p : Deg0Alg Q k) (Deg0Path.nil v) = 0 := by
          intro v; rw [coeff_single, if_neg]; intro h; rw [h] at hp; exact hp rfl
        simp only [this, single_zero, Finset.sum_const_zero]; rfl
    | hadd a b ha hb =>
      simp only [coeff_add, single_add', Finset.sum_add_distrib]
      rw [← hh_add, ha, hb, hh_add]
  · intro f
    funext w
    rw [phi_mk, coeff_sum]
    simp only [coeff_single, nil_eq_iff]
    simp

end P2d

section P3
variable {Q : Quiver} {k : Type} [CommRing k] (W : Potential Q k)

theorem chernProj_eq (P : ProjRep Q k) : chernProj W P = hh0Mk (∑ i, P.E i i) := by
  unfold chernProj; rw [listSum_eq, ← Fin.sum_univ_def]

theorem matMul_eq {r s t : ℕ} (A : Fin r → Fin s → Deg0Alg Q k) (B : Fin s → Fin t → Deg0Alg Q k)
    (i : Fin r) (l : Fin t) : matMul A B i l = ∑ j, d0Mul (A i j) (B j l) := by
  unfold matMul; rw [listSum_eq, ← Fin.sum_univ_def]

theorem p3a (P₁ P₂ : ProjRep Q k) (h : ProjIso P₁ P₂) : chernProj W P₁ = chernProj W P₂ := by
  obtain ⟨U, V, h1, h2⟩ := h
  rw [chernProj_eq, chernProj_eq, ← h1, ← h2]
  calc (hh0Mk (∑ i, matMul U V i i) : HH0 Q W)
      = ∑ i, ∑ j, hh0Mk (d0Mul (U i j) (V j i)) := by simp only [matMul_eq, hh_sum]
    _ = ∑ i, ∑ j, hh0Mk (d0Mul (V j i) (U i j)) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hh_comm _ _))
    _ = ∑ j, ∑ i, hh0Mk (d0Mul (V j i) (U i j)) := Finset.sum_comm
    _ = hh0Mk (∑ j, matMul V U j j) := by simp only [matMul_eq, hh_sum]

theorem p3b (P₁ P₂ : ProjRep Q k) :
    chernProj W (P₁.directSum P₂) = hh0Add (chernProj W P₁) (chernProj W P₂) := by
  rw [chernProj_eq, chernProj_eq, chernProj_eq, hh_add_def, hh_add]
  congr 1
  show ∑ i : Fin (P₁.r + P₂.r), (P₁.directSum P₂).E i i = _
  rw [Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl; intro i _; simp [ProjRep.directSum]
  · apply Finset.sum_congr rfl; intro i _; simp [ProjRep.directSum]

theorem p3c (C₁ C₂ : PerfComplex Q k) :
    chernPerf W (C₁ ++ C₂) = hh0Add (chernPerf W C₁) (chernPerf W C₂) := by
  induction C₁ with
  | nil => show chernPerf W C₂ = hh0Add hh0Zero _; rw [hh_add_def, hh_zero_def, zero_add]
  | cons x C₁ ih =>
    obtain ⟨n, P⟩ := x
    show hh0Add _ (chernPerf W (C₁ ++ C₂)) = hh0Add (hh0Add _ (chernPerf W C₁)) _
    rw [ih]; simp only [hh_add_def, add_assoc]

theorem kSign_succ (n : ℕ) : kSign k (n + 1) = - kSign k n := by
  rw [kSign_add]; simp [kSign]

theorem p3d (C : PerfComplex Q k) : chernPerf W (PerfComplex.shift C) = hh0Neg (chernPerf W C) := by
  induction C with
  | nil => show hh0Zero = hh0Neg hh0Zero; rw [hh_neg_def, hh_zero_def, neg_zero]
  | cons x C ih =>
    obtain ⟨n, P⟩ := x
    show hh0Add (hh0Smul (kSign k (n + 1)) _) (chernPerf W (PerfComplex.shift C)) = hh0Neg (hh0Add _ _)
    rw [ih, kSign_succ]
    simp only [hh_add_def, hh_neg_def, hh_smul_def, hh_neg_smul, neg_add]

theorem p3e (v : Fin Q.nV) : chernProj W (vertexProj Q k v) = hh0Mk (d0Idem Q k v) := by
  rw [chernProj_eq]
  show hh0Mk (∑ i : Fin 1, d0Idem Q k v) = _
  rw [Fin.sum_univ_one]

theorem chernPerf_filterMap (p q : Fin Q.nA → Fin Q.nV) (m : ℕ) (v : Fin Q.nV) (l : List (Fin Q.nA)) :
    chernPerf W (l.filterMap fun a => if p a = v then some (m, vertexProj Q k (q a)) else none) =
      kSign k m • hh0ListSum (l.filterMap fun a =>
        if p a = v then some (hh0Mk (W := W) (d0Idem Q k (q a))) else none) := by
  induction l with
  | nil => show hh0Zero = _ • hh0Zero; rw [hh_zero_def, hh_smul_zero]
  | cons a l ih =>
    simp only [List.filterMap_cons]
    split_ifs with h
    · show hh0Add (hh0Smul _ (chernProj W _)) (chernPerf W _) = _ • hh0Add _ (hh0ListSum _)
      rw [ih, p3e, hh_add_def, hh_add_def, hh_smul_def, hh_smul_add]
    · exact ih

theorem p3f (v : Fin Q.nV) :
    chernPerf W (vertexSimpleRes Q k v) =
      hh0Sub
        (hh0ListSum ((List.finRange Q.nA).filterMap fun a =>
          if Q.tgt a = v then some (hh0Mk (W := W) (d0Idem Q k (Q.src a))) else none))
        (hh0ListSum ((List.finRange Q.nA).filterMap fun a =>
          if Q.src a = v then some (hh0Mk (W := W) (d0Idem Q k (Q.tgt a))) else none)) := by
  unfold vertexSimpleRes
  rw [p3c, p3c, p3c, chernPerf_filterMap W Q.src Q.tgt 1 v, chernPerf_filterMap W Q.tgt Q.src 2 v]
  show hh0Add (hh0Add (hh0Add (hh0Add (hh0Smul (kSign k 0) (chernProj W _)) hh0Zero) _) _)
    (hh0Add (hh0Smul (kSign k 3) (chernProj W _)) hh0Zero) = _
  have k0 : kSign k 0 = 1 := by simp [kSign]
  have k1 : kSign k 1 = -1 := by simp [kSign]
  have k2 : kSign k 2 = 1 := by simp [kSign]
  have k3 : kSign k 3 = -1 := by simp [kSign]
  rw [k0, k1, k2, k3]
  simp only [hh_add_def, hh_smul_def, hh_zero_def, hh_sub_def, hh_neg_smul, hh_one_smul]
  abel

theorem hhListSum_filterMap {β : Type} (P : β → Prop) [DecidablePred P] (G : β → HH0 Q W) (l : List β) :
    hh0ListSum (l.filterMap fun a => if P a then some (G a) else none) =
      (l.map fun a => if P a then G a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filterMap_cons, List.map_cons, List.sum_cons]
    split_ifs with h
    · show hh0Add _ (hh0ListSum _) = _; rw [ih]; rfl
    · rw [ih, zero_add]

theorem len_filter {α : Type} (b : α → Bool) (l : List α) :
    (l.filter b).length = (l.map fun a => if b a then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.filter_cons, List.map_cons, List.sum_cons]; split_ifs <;> simp [ih]; omega

theorem card_eq_len {n : ℕ} (b : Fin n → Bool) :
    (Finset.univ.filter fun a => b a = true).card = ((List.finRange n).filter b).length := by
  rw [Finset.card_filter, len_filter, Fin.sum_univ_def]

theorem fiber (p q : Fin Q.nA → Fin Q.nV) (v : Fin Q.nV) (G : Fin Q.nV → HH0 Q W) :
    (∑ a, if p a = v then G (q a) else 0) =
      ∑ u, ((List.finRange Q.nA).filter fun a => p a == v && q a == u).length • G u := by
  have h1 : ∀ a, (if p a = v then G (q a) else 0) = ∑ u, if p a = v ∧ q a = u then G u else 0 := by
    intro a
    by_cases h : p a = v
    · simp [h]
    · simp [h]
  simp only [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, ← card_eq_len]
  congr 2
  ext a; simp

theorem p3g (v : Fin Q.nV)
    (h : ∀ u : Fin Q.nV,
      ((List.finRange Q.nA).filter fun a => Q.src a == u && Q.tgt a == v).length =
      ((List.finRange Q.nA).filter fun a => Q.src a == v && Q.tgt a == u).length) :
    chernPerf W (vertexSimpleRes Q k v) = hh0Zero := by
  have e1 := fiber W Q.tgt Q.src v (fun u => hh0Mk (W := W) (d0Idem Q k u))
  have e2 := fiber W Q.src Q.tgt v (fun u => hh0Mk (W := W) (d0Idem Q k u))
  rw [p3f, hhListSum_filterMap, hhListSum_filterMap, ← Fin.sum_univ_def, ← Fin.sum_univ_def,
    e1, e2, hh_sub_def, hh_zero_def, sub_eq_zero]
  apply Finset.sum_congr rfl
  intro u _
  rw [← h u]
  congr 2
  apply List.filter_congr
  intro a _
  rw [Bool.and_comm]

end P3

section P4
variable {Q : Quiver} {k : Type} [CommRing k]

theorem phi_idem (W : Potential Q k) (hW : W = []) (v w : Fin Q.nV) :
    phiMap W hW (hh0Mk (d0Idem Q k v)) w = if v = w then 1 else 0 := by
  rw [phi_mk, d0Idem, coeff_single]; simp only [nil_eq_iff]

theorem phi_zero (W : Potential Q k) (hW : W = []) (w : Fin Q.nV) : phiMap W hW hh0Zero w = 0 :=
  coeff_zero _

theorem phi_neg (W : Potential Q k) (hW : W = []) (a : HH0 Q W) (w : Fin Q.nV) :
    phiMap W hW (hh0Neg a) w = - phiMap W hW a w := by
  refine Quot.inductionOn a fun x => ?_
  show FreeMod.coeff (-x) _ = _; rw [coeff_neg]; rfl

end P4

end OMA.P_mo_299032

open OMA.P_mo_299032

theorem OMA.solution : type_of% @OMA.S_mo_299032.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro Q k _ W
    exact ⟨fun x y z => g_mul_assoc x y z, fun x => ⟨gOne_mul x, mul_gOne x⟩, idem_mul_idem,
      D_add W, D_smul W, fun n x y hx => D_mul_homog W n x y hx, fun n x hx => D_homog W n x hx,
      fun x hx => D_homog0 W x hx, DD W⟩
  · intro Q k _ W
    exact ⟨part2a W, fun p hp => hh_noncyclic 1 p hp, fun p q _ _ => hh_comm _ _,
      fun hA hW => part2d W hA hW⟩
  · intro Q k _ W
    exact ⟨p3a W, p3b W, p3c W, p3d W, p3e W, p3f W, p3g W⟩
  · intro v0 v1 W0
    have hW : W0 = [] := rfl
    have e0 : chernPerf W0 (vertexSimpleRes quiverA2 ℤ v0) =
        hh0Neg (hh0Mk (W := W0) (d0Idem quiverA2 ℤ v1)) := by
      rw [p3f]
      show hh0Sub (hh0ListSum []) (hh0ListSum [hh0Mk (W := W0) (d0Idem quiverA2 ℤ v1)]) = _
      simp only [hh0ListSum, hh_add_def, hh_sub_def, hh_neg_def, hh_zero_def]
      abel
    have e1 : chernPerf W0 (vertexSimpleRes quiverA2 ℤ v1) =
        hh0Mk (W := W0) (d0Idem quiverA2 ℤ v0) := by
      rw [p3f]
      show hh0Sub (hh0ListSum [hh0Mk (W := W0) (d0Idem quiverA2 ℤ v0)]) (hh0ListSum []) = _
      simp only [hh0ListSum, hh_add_def, hh_sub_def, hh_zero_def]
      abel
    refine ⟨?_, ?_, ?_, e0, ?_, e1, ?_⟩
    · intro h
      have := congrArg (fun a => phiMap W0 hW a v0) h
      simp only [phi_idem, phi_zero] at this
      exact absurd this (by decide)
    · intro h
      have := congrArg (fun a => phiMap W0 hW a v1) h
      simp only [phi_idem, phi_zero] at this
      exact absurd this (by decide)
    · intro h
      have := congrArg (fun a => phiMap W0 hW a v0) h
      simp only [phi_idem] at this
      exact absurd this (by decide)
    · rw [e0]; intro h
      have := congrArg (fun a => phiMap W0 hW a v1) h
      simp only [phi_neg, phi_idem, phi_zero] at this
      exact absurd this (by decide)
    · rw [e1]; intro h
      have := congrArg (fun a => phiMap W0 hW a v0) h
      simp only [phi_idem, phi_zero] at this
      exact absurd this (by decide)
  · intro v0 ax ay az p ps
    refine ⟨?_, ?_, ?_, p3e _ v0, p3g _ v0 (by decide)⟩
    · rfl
    · rfl
    · rfl
