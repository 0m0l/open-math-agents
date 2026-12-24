import OMAStatements.S_mo_256117
import Mathlib

open OMA.S_mo_256117

namespace OMA.A256117

universe u

abbrev crInst (R : CommRingData.{u}) : CommRing R.Carrier :=
  letI : Add R.Carrier := ⟨R.add⟩
  letI : Mul R.Carrier := ⟨R.mul⟩
  letI : Neg R.Carrier := ⟨R.neg⟩
  letI : Zero R.Carrier := ⟨R.zero⟩
  letI : One R.Carrier := ⟨R.one⟩
  CommRing.ofMinimalAxioms R.add_assoc R.zero_add
    (fun a => by
      show R.add (R.neg a) a = R.zero
      rw [R.add_comm]; exact R.add_neg a)
    R.mul_assoc R.mul_comm R.one_mul R.left_distrib

instance instCR (R : CommRingData.{u}) : CommRing R.Carrier := crInst R

theorem rAdd (R : CommRingData.{u}) (a b : R.Carrier) : R.add a b = a + b := rfl
theorem rMul (R : CommRingData.{u}) (a b : R.Carrier) : R.mul a b = a * b := rfl
theorem rNeg (R : CommRingData.{u}) (a : R.Carrier) : R.neg a = -a := rfl
theorem rZero (R : CommRingData.{u}) : R.zero = 0 := rfl
theorem rOne (R : CommRingData.{u}) : R.one = 1 := rfl

section ToF

variable {α : Type u} [DecidableEq α]

theorem sum_single_apply (R : CommRingData.{u}) (l : List (α × R.Carrier)) (a : α) :
    (l.map (fun p => Finsupp.single p.1 p.2)).sum a = evalList R l a := by
  induction l with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, Finsupp.single_apply, evalList, ih]
    split_ifs
    · rfl
    · exact zero_add _

noncomputable def toF (R : CommRingData.{u}) (x : FreeMod R α) : α →₀ R.Carrier :=
  Quot.liftOn x (fun l => (l.map (fun p => Finsupp.single p.1 p.2)).sum) (fun l₁ l₂ h => by
    apply Finsupp.ext; intro a; rw [sum_single_apply, sum_single_apply]; exact h a)

theorem toF_apply (R : CommRingData.{u}) (x : FreeMod R α) (a : α) :
    toF R x a = FreeMod.coeff R x a := by
  induction x using Quot.inductionOn with
  | _ l => exact sum_single_apply R l a

theorem toF_inj (R : CommRingData.{u}) {x y : FreeMod R α} (h : toF R x = toF R y) : x = y :=
  FreeMod.ext_def R (fun a => by rw [← toF_apply, ← toF_apply, h])

theorem toF_add (R : CommRingData.{u}) (x y : FreeMod R α) :
    toF R (FreeMod.add R x y) = toF R x + toF R y := by
  apply Finsupp.ext; intro a
  rw [toF_apply, FreeMod.coeff_add_def, Finsupp.add_apply, toF_apply, toF_apply]; rfl

theorem toF_smul (R : CommRingData.{u}) (r : R.Carrier) (x : FreeMod R α) :
    toF R (FreeMod.smul R r x) = r • toF R x := by
  apply Finsupp.ext; intro a
  rw [toF_apply, FreeMod.coeff_smul_def, Finsupp.smul_apply, toF_apply]; rfl

theorem toF_zero (R : CommRingData.{u}) : toF R (FreeMod.zero R : FreeMod R α) = 0 := by
  apply Finsupp.ext; intro a
  rw [toF_apply]; rfl

theorem toF_basis (R : CommRingData.{u}) (a : α) :
    toF R (FreeMod.basis R a) = Finsupp.single a 1 := by
  apply Finsupp.ext; intro b
  rw [toF_apply, Finsupp.single_apply]
  show (if a = b then R.add R.one R.zero else R.zero) = _
  split_ifs
  · exact add_zero _
  · rfl

theorem toF_sumList (R : CommRingData.{u}) (L : List (FreeMod R α)) :
    toF R (FreeMod.sumList R L) = (L.map (toF R)).sum := by
  induction L with
  | nil => exact toF_zero R
  | cons x rest ih =>
    simp only [FreeMod.sumList, List.map_cons, List.sum_cons]
    rw [toF_add, ih]

theorem toF_extend {β : Type u} [DecidableEq β] (R : CommRingData.{u}) (f : α → FreeMod R β)
    (x : FreeMod R α) :
    toF R (FreeMod.extend R f x) =
      Finsupp.linearCombination R.Carrier (fun a => toF R (f a)) (toF R x) := by
  induction x using Quot.inductionOn with
  | _ l =>
    show toF R (FreeMod.extendList R f l) = _
    have h1 : toF R (FreeMod.extendList R f l) = (l.map (fun p => p.2 • toF R (f p.1))).sum := by
      induction l with
      | nil => exact toF_zero R
      | cons p rest ih =>
        obtain ⟨a, r⟩ := p
        simp only [FreeMod.extendList, List.map_cons, List.sum_cons]
        rw [toF_add, toF_smul, ih]
    rw [h1]
    show _ = Finsupp.linearCombination R.Carrier (fun a => toF R (f a))
      (l.map (fun p => Finsupp.single p.1 p.2)).sum
    rw [map_list_sum, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    simp [Finsupp.linearCombination_single]

end ToF


section Words

variable {I : Type u}

def consW (x : I) (w : Word I) : Word I := ⟨x :: w.1, List.cons_ne_nil _ _⟩

def oneW (x : I) : Word I := ⟨[x], List.cons_ne_nil _ _⟩

def catW (p q : Word I) : Word I :=
  ⟨p.1 ++ q.1, fun h => p.2 (List.append_eq_nil_iff.mp h).1⟩

theorem word_ext {p q : Word I} (h : p.1 = q.1) : p = q := Subtype.ext h

theorem consW_inj {x y : I} {p q : Word I} (h : consW x p = consW y q) : x = y ∧ p = q := by
  have h' : x :: p.1 = y :: q.1 := congrArg Subtype.val h
  rw [List.cons.injEq] at h'
  exact ⟨h'.1, word_ext h'.2⟩

theorem consW_ne_oneW {x y : I} {p : Word I} : consW x p ≠ oneW y := by
  intro h
  have h' : x :: p.1 = [y] := congrArg Subtype.val h
  rw [List.cons.injEq] at h'
  exact p.2 h'.2

theorem len_pos (w : Word I) : 0 < w.1.length := List.length_pos_iff.mpr w.2

theorem mem_splits : ∀ (l : List I) (p q : Word I), (p, q) ∈ splits l ↔ p.1 ++ q.1 = l
  | [], p, q => by
    simp only [splits, List.not_mem_nil, false_iff]
    intro h
    exact p.2 (List.append_eq_nil_iff.mp h).1
  | [x], p, q => by
    have h1 := len_pos p
    have h2 := len_pos q
    simp only [splits, List.not_mem_nil, false_iff]
    intro h
    have := congrArg List.length h
    simp only [List.length_append, List.length_singleton] at this
    omega
  | x :: y :: rest, p, q => by
    obtain ⟨pl, hp⟩ := p
    simp only [splits, List.mem_cons, List.mem_map, Prod.mk.injEq, Prod.exists]
    cases pl with
    | nil => exact absurd rfl hp
    | cons a pt =>
      constructor
      · rintro (⟨h1, h2⟩ | ⟨c1, c2, hc, h1, h2⟩)
        · have e1 : a :: pt = [x] := congrArg Subtype.val h1
          rw [List.cons.injEq] at e1
          obtain ⟨e1a, e1b⟩ := e1
          subst e1a e1b h2
          rfl
        · have e1 : x :: c1.1 = a :: pt := congrArg Subtype.val h1
          rw [List.cons.injEq] at e1
          have := (mem_splits (y :: rest) c1 c2).mp hc
          subst h2
          show (a :: pt) ++ c2.1 = _
          rw [← e1.1, ← e1.2]
          simp [this]
      · intro h
        have h' : a :: (pt ++ q.1) = x :: y :: rest := h
        rw [List.cons.injEq] at h'
        by_cases hpt : pt = []
        · left
          subst hpt
          refine ⟨word_ext ?_, word_ext ?_⟩
          · show [a] = [x]
            rw [h'.1]
          · show q.1 = y :: rest
            simpa using h'.2
        · right
          refine ⟨⟨pt, hpt⟩, q, ?_, word_ext ?_, rfl⟩
          · rw [mem_splits]; exact h'.2
          · show x :: pt = a :: pt
            rw [h'.1]

theorem nodup_splits : ∀ (l : List I), (splits l).Nodup
  | [] => List.nodup_nil
  | [_] => List.nodup_nil
  | x :: y :: rest => by
    simp only [splits]
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro hm
      rw [List.mem_map] at hm
      obtain ⟨c, _, hc⟩ := hm
      have e : x :: c.1.1 = [x] := congrArg (fun t => t.1.1) hc
      rw [List.cons.injEq] at e
      exact c.1.2 e.2
    · refine List.Nodup.map ?_ (nodup_splits (y :: rest))
      intro c d h
      have e1 : x :: c.1.1 = x :: d.1.1 := congrArg (fun t => t.1.1) h
      have e2 : c.2 = d.2 := congrArg (fun t => t.2) h
      rw [List.cons.injEq] at e1
      exact Prod.ext (word_ext e1.2) e2

theorem mem_prefixes : ∀ (l : List I) (v : Word I) (z : List I),
    (v, z) ∈ prefixesNonempty l ↔ v.1 ++ z = l
  | [], v, z => by
    simp only [prefixesNonempty, List.not_mem_nil, false_iff]
    intro h
    rw [List.append_eq_nil_iff] at h
    exact v.2 h.1
  | x :: rest, v, z => by
    obtain ⟨vl, hv⟩ := v
    simp only [prefixesNonempty, List.mem_cons, List.mem_map, Prod.mk.injEq, Prod.exists]
    cases vl with
    | nil => exact absurd rfl hv
    | cons a vt =>
      constructor
      · rintro (⟨h1, h2⟩ | ⟨c1, c2, hc, h1, h2⟩)
        · have e1 : a :: vt = [x] := congrArg Subtype.val h1
          rw [List.cons.injEq] at e1
          obtain ⟨e1a, e1b⟩ := e1
          subst e1a e1b h2
          rfl
        · have e1 : x :: c1.1 = a :: vt := congrArg Subtype.val h1
          rw [List.cons.injEq] at e1
          have := (mem_prefixes rest c1 c2).mp hc
          subst h2
          show (a :: vt) ++ c2 = _
          rw [← e1.1, ← e1.2]
          simp [this]
      · intro h
        have h' : a :: (vt ++ z) = x :: rest := h
        rw [List.cons.injEq] at h'
        by_cases hvt : vt = []
        · left
          subst hvt
          refine ⟨word_ext ?_, ?_⟩
          · show [a] = [x]
            rw [h'.1]
          · simpa using h'.2
        · right
          refine ⟨⟨vt, hvt⟩, z, ?_, word_ext ?_, rfl⟩
          · rw [mem_prefixes]; exact h'.2
          · show x :: vt = a :: vt
            rw [h'.1]

theorem nodup_prefixes : ∀ (l : List I), (prefixesNonempty l).Nodup
  | [] => List.nodup_nil
  | x :: rest => by
    simp only [prefixesNonempty]
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro hm
      rw [List.mem_map] at hm
      obtain ⟨c, _, hc⟩ := hm
      have e : x :: c.1.1 = [x] := congrArg (fun t => t.1.1) hc
      rw [List.cons.injEq] at e
      exact c.1.2 e.2
    · refine List.Nodup.map ?_ (nodup_prefixes rest)
      intro c d h
      have e1 : x :: c.1.1 = x :: d.1.1 := congrArg (fun t => t.1.1) h
      have e2 : c.2 = d.2 := congrArg (fun t => t.2) h
      rw [List.cons.injEq] at e1
      exact Prod.ext (word_ext e1.2) e2

theorem splits_cons2 (x y : I) (rest : List I) :
    splits (x :: y :: rest) =
      (oneW x, ⟨y :: rest, List.cons_ne_nil _ _⟩) ::
        (splits (y :: rest)).map (fun p => (consW x p.1, p.2)) := rfl

theorem prefixes_cons (x : I) (rest : List I) :
    prefixesNonempty (x :: rest) =
      (oneW x, rest) :: (prefixesNonempty rest).map (fun p => (consW x p.1, p.2)) := rfl

theorem sum_splits_eq_prefixes {M : Type*} [AddCommMonoid M] :
    ∀ (l : List I) (g : Word I × Word I → M),
    ((splits l).map g).sum =
      ((prefixesNonempty l).map (fun p => if h : p.2 ≠ [] then g (p.1, ⟨p.2, h⟩) else 0)).sum
  | [], g => by simp [splits, prefixesNonempty]
  | [x], g => by simp [splits, prefixesNonempty]
  | x :: y :: rest, g => by
    have ih := sum_splits_eq_prefixes (y :: rest) (fun c => g (consW x c.1, c.2))
    rw [splits_cons2, prefixes_cons, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      List.map_map, List.map_map]
    rw [dif_pos (List.cons_ne_nil _ _)]
    congr 1

end Words

section Part1

variable {I : Type u} [DecidableEq I]

theorem lsum_apply {γ : Type*} {K : Type*} [AddCommMonoid K] (L : List (γ →₀ K)) (e : γ) :
    L.sum e = (L.map (fun f => f e)).sum := by
  induction L with
  | nil => rfl
  | cons f rest ih => simp [ih]

theorem lsum_ite_eq {γ : Type*} [DecidableEq γ] {K : Type*} [Semiring K] (L : List γ)
    (hL : L.Nodup) (a : γ) :
    (L.map (fun c => if c = a then (1 : K) else 0)).sum = if a ∈ L then 1 else 0 := by
  induction L with
  | nil => simp
  | cons b rest ih =>
    rw [List.nodup_cons] at hL
    simp only [List.map_cons, List.sum_cons, ih hL.2, List.mem_cons]
    by_cases h : b = a
    · subst h
      simp [hL.1]
    · have h' : ¬ a = b := fun h'' => h h''.symm
      simp [h, h']

theorem toF_deconcat (R : CommRingData.{u}) (w : Word I) :
    toF R (deconcat R w) = ((splits w.1).map (fun c => Finsupp.single c (1 : R.Carrier))).sum := by
  simp only [deconcat, toF_sumList, List.map_map, Function.comp_def, toF_basis]

theorem part1 (R : CommRingData.{u}) : IsCoassociative R (I := I) := by
  intro w
  apply toF_inj
  apply Finsupp.ext
  rintro ⟨⟨x, y⟩, z⟩
  simp only [toF_extend, toF_deconcat, map_list_sum, List.map_map, Function.comp_def,
    Finsupp.linearCombination_single, one_smul, toF_basis]
  rw [lsum_apply, lsum_apply]
  simp only [List.map_map, Function.comp_def, lsum_apply, Finsupp.single_apply]
  have hL : ∀ c : Word I × Word I,
      (List.map (fun q : Word I × Word I => if ((q.1, q.2), c.2) = ((x, y), z) then (1 : R.Carrier) else 0)
        (splits c.1.1)).sum = if c = (catW x y, z) then 1 else 0 := by
    intro c
    by_cases hz : c.2 = z
    · have : ∀ q : Word I × Word I, (((q.1, q.2), c.2) = ((x, y), z)) ↔ q = (x, y) := by
        intro q
        simp [hz, Prod.ext_iff]
      simp only [this]
      rw [lsum_ite_eq _ (nodup_splits _) (x, y)]
      have h2 : (x, y) ∈ splits c.1.1 ↔ c = (catW x y, z) := by
        rw [mem_splits]
        constructor
        · intro h
          exact Prod.ext (word_ext h.symm) hz
        · intro h
          rw [h]
          rfl
      simp only [h2]
    · have h2 : ¬ c = (catW x y, z) := fun h => hz (by rw [h])
      simp [hz, h2, Prod.ext_iff]
  have hR : ∀ c : Word I × Word I,
      (List.map (fun q : Word I × Word I => if ((c.1, q.1), q.2) = ((x, y), z) then (1 : R.Carrier) else 0)
        (splits c.2.1)).sum = if c = (x, catW y z) then 1 else 0 := by
    intro c
    by_cases hx : c.1 = x
    · have : ∀ q : Word I × Word I, (((c.1, q.1), q.2) = ((x, y), z)) ↔ q = (y, z) := by
        intro q
        simp [hx, Prod.ext_iff]
      simp only [this]
      rw [lsum_ite_eq _ (nodup_splits _) (y, z)]
      have h2 : (y, z) ∈ splits c.2.1 ↔ c = (x, catW y z) := by
        rw [mem_splits]
        constructor
        · intro h
          exact Prod.ext hx (word_ext h.symm)
        · intro h
          rw [h]
          rfl
      simp only [h2]
    · have h2 : ¬ c = (x, catW y z) := fun h => hx (by rw [h])
      simp [hx, h2, Prod.ext_iff]
  simp only [hL, hR]
  rw [lsum_ite_eq _ (nodup_splits _) (catW x y, z), lsum_ite_eq _ (nodup_splits _) (x, catW y z)]
  have h3 : (catW x y, z) ∈ splits w.1 ↔ (x, catW y z) ∈ splits w.1 := by
    rw [mem_splits, mem_splits]
    simp [catW, List.append_assoc]
  by_cases h : (catW x y, z) ∈ splits w.1
  · rw [if_pos h, if_pos (h3.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (h3.mpr h'))]

end Part1

section CLdef

variable {I : Type u} [DecidableEq I]

theorem lsum_single_apply {γ : Type*} [DecidableEq γ] {K : Type*} [Semiring K] (L : List γ)
    (hL : L.Nodup) (e : γ) :
    (L.map (fun c => Finsupp.single c (1 : K))).sum e = if e ∈ L then 1 else 0 := by
  rw [lsum_apply, List.map_map]
  have : ((fun f : γ →₀ K => f e) ∘ fun c => Finsupp.single c (1 : K)) = fun c => if c = e then 1 else 0 := by
    funext c
    simp [Finsupp.single_apply]
  rw [this, lsum_ite_eq L hL e]

theorem lc_apply_point {α β : Type*} [DecidableEq α] {K : Type*} [CommSemiring K] (v : α →₀ K) (G : α → β →₀ K)
    (b : β) (a₀ : α) (c : K) (hG : ∀ a, G a b = if a = a₀ then c else 0) :
    Finsupp.linearCombination K G v b = v a₀ * c := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum_apply]
  simp only [Finsupp.smul_apply, hG, smul_eq_mul, mul_ite, mul_zero]
  rw [Finsupp.sum_ite_eq']
  by_cases h : a₀ ∈ v.support
  · simp [h]
  · rw [if_neg h]
    have : v a₀ = 0 := Finsupp.notMem_support_iff.mp h
    rw [this, zero_mul]

theorem lc_apply_zero {α β : Type*} {K : Type*} [CommSemiring K] (v : α →₀ K) (G : α → β →₀ K)
    (b : β) (hG : ∀ a, G a b = 0) :
    Finsupp.linearCombination K G v b = 0 := by
  rw [Finsupp.linearCombination_apply, Finsupp.sum_apply]
  simp [hG]

def CL (R : CommRingData.{u}) (deg : I → ℤ) (d : ℤ) (M : Word I → Word I → R.Carrier) : Prop :=
  ∀ w p q, M w (catW p q) =
    ((splits w.1).map (fun c => (if c.2 = q then M c.1 p else 0) +
        signR R (d * degWord deg c.1) * (if c.1 = p then M c.2 q else 0))).sum

theorem eval_lhs (R : CommRingData.{u}) (F : Word I → FreeMod R (Word I)) (w p q : Word I) :
    toF R (FreeMod.extend R (deconcat R) (F w)) (p, q) = toF R (F w) (catW p q) := by
  rw [toF_extend]
  refine (lc_apply_point _ _ _ (catW p q) 1 ?_).trans (mul_one _)
  intro x
  rw [toF_deconcat, lsum_single_apply _ (nodup_splits _)]
  by_cases h : x = catW p q
  · rw [if_pos h, if_pos ((mem_splits x.1 p q).mpr (by rw [h]; rfl))]
  · rw [if_neg h, if_neg (fun h' => h (word_ext ((mem_splits x.1 p q).mp h').symm))]

end CLdef

section CLiff

variable {I : Type u} [DecidableEq I]

theorem eval_rhs (R : CommRingData.{u}) (g : Word I × Word I → FreeMod R ((Word I) × (Word I)))
    (w : Word I) (e : Word I × Word I) :
    toF R (FreeMod.extend R g (deconcat R w)) e = ((splits w.1).map (fun c => toF R (g c) e)).sum := by
  rw [toF_extend, toF_deconcat, map_list_sum, lsum_apply]
  simp only [List.map_map, Function.comp_def, Finsupp.linearCombination_single, one_smul]

theorem eval_tl (R : CommRingData.{u}) (F : Word I → FreeMod R (Word I)) (c : Word I × Word I)
    (p q : Word I) :
    toF R (tensorLeft R F c) (p, q) = if c.2 = q then toF R (F c.1) p else 0 := by
  unfold tensorLeft
  rw [toF_extend]
  by_cases h : c.2 = q
  · rw [if_pos h]
    refine (lc_apply_point _ _ _ p 1 ?_).trans (mul_one _)
    intro a'
    rw [toF_basis, Finsupp.single_apply]
    simp [h]
  · rw [if_neg h]
    apply lc_apply_zero
    intro a'
    rw [toF_basis, Finsupp.single_apply]
    simp [h]

theorem eval_tr (R : CommRingData.{u}) (degA : Word I → ℤ) (d : ℤ)
    (F : Word I → FreeMod R (Word I)) (c : Word I × Word I) (p q : Word I) :
    toF R (tensorRight R degA d F c) (p, q) =
      signR R (d * degA c.1) * (if c.1 = p then toF R (F c.2) q else 0) := by
  unfold tensorRight
  rw [toF_smul, Finsupp.smul_apply, toF_extend, smul_eq_mul]
  congr 1
  by_cases h : c.1 = p
  · rw [if_pos h]
    refine (lc_apply_point _ _ _ q 1 ?_).trans (mul_one _)
    intro b'
    rw [toF_basis, Finsupp.single_apply]
    simp [h]
  · rw [if_neg h]
    apply lc_apply_zero
    intro b'
    rw [toF_basis, Finsupp.single_apply]
    simp [h]

theorem IsCoder_iff (R : CommRingData.{u}) (deg : I → ℤ) (d : ℤ) (F : Word I → FreeMod R (Word I))
    (hdeg : ∀ w u, FreeMod.coeff R (F w) u ≠ R.zero → degWord deg u = degWord deg w + d) :
    IsCoderivation R deg (⟨F, hdeg⟩ : GradedEndo R I deg d) ↔
      CL R deg d (fun w x => toF R (F w) x) := by
  have key : ∀ (w p q : Word I),
      toF R (FreeMod.extend R (fun p => FreeMod.add R (tensorLeft R F p)
        (tensorRight R (degWord deg) d F p)) (deconcat R w)) (p, q) =
      ((splits w.1).map (fun c => (if c.2 = q then toF R (F c.1) p else 0) +
        signR R (d * degWord deg c.1) * (if c.1 = p then toF R (F c.2) q else 0))).sum := by
    intro w p q
    rw [eval_rhs]
    congr 1
    apply List.map_congr_left
    intro c _
    rw [toF_add, Finsupp.add_apply, eval_tl, eval_tr]
  constructor
  · intro h w p q
    have := congrArg (fun t => toF R t (p, q)) (h w)
    simp only at this
    rw [eval_lhs, key] at this
    exact this
  · intro h w
    apply toF_inj
    apply Finsupp.ext
    rintro ⟨p, q⟩
    rw [eval_lhs, key]
    exact h w p q

end CLiff

section Signs

variable (R : CommRingData.{u})

theorem signR_eq (k : ℤ) : signR R k = if k % 2 = 0 then (1 : R.Carrier) else -1 := rfl

theorem signR_add (a b : ℤ) : signR R (a + b) = signR R a * signR R b := by
  simp only [signR_eq]
  rcases Int.emod_two_eq_zero_or_one a with ha | ha <;>
    rcases Int.emod_two_eq_zero_or_one b with hb | hb <;>
    simp [Int.add_emod, ha, hb]

theorem signR_zero : signR R 0 = 1 := by
  simp [signR_eq]

theorem signR_mul_self (a : ℤ) : signR R a * signR R a = 1 := by
  rw [← signR_add]
  have : a + a = 2 * a := by ring
  rw [this]
  simp [signR_eq, Int.mul_emod_right]

theorem signR_congr {a b : ℤ} (h : (a - b) % 2 = 0) : signR R a = signR R b := by
  have h1 : a = (a - b) + b := by ring
  rw [h1, signR_add]
  have h2 : signR R (a - b) = 1 := by simp [signR_eq, h]
  rw [h2, one_mul]

end Signs

section UD

variable {γ : Type*} {K : Type*} [AddCommMonoid K]

theorem sum_ite_unique (L : List γ) (hL : L.Nodup) (c₀ : γ) (hc₀ : c₀ ∈ L) (P : γ → Prop)
    [DecidablePred P] (hP : ∀ c ∈ L, P c → c = c₀) (hP0 : P c₀) (f : γ → K) :
    (L.map (fun c => if P c then f c else 0)).sum = f c₀ := by
  induction L with
  | nil => exact absurd hc₀ List.not_mem_nil
  | cons a rest ih =>
    rw [List.nodup_cons] at hL
    rw [List.map_cons, List.sum_cons]
    by_cases ha : a = c₀
    · subst ha
      rw [if_pos hP0]
      have : (rest.map (fun c => if P c then f c else 0)).sum = 0 := by
        apply List.sum_eq_zero
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨c, hc, rfl⟩ := hx
        rw [if_neg]
        intro hPc
        have := hP c (List.mem_cons_of_mem _ hc) hPc
        subst this
        exact hL.1 hc
      rw [this, add_zero]
    · have hPa : ¬ P a := fun h => ha (hP a List.mem_cons_self h)
      rw [if_neg hPa, zero_add]
      have hc₀' : c₀ ∈ rest := by
        rcases List.mem_cons.mp hc₀ with h | h
        · exact absurd h.symm ha
        · exact h
      exact ih hL.2 hc₀' (fun c hc hPc => hP c (List.mem_cons_of_mem _ hc) hPc)

end UD

section Heads

variable {I : Type u}

def hdF (z : List I) (y : I) : Word I := ⟨y :: z, List.cons_ne_nil _ _⟩

def hdW (x : Word I) : I := x.1.head x.2

def tlW (x : Word I) : List I := x.1.tail

theorem hdF_inj (z : List I) : Function.Injective (hdF z) := by
  intro y y' h
  have h' : y :: z = y' :: z := congrArg Subtype.val h
  exact (List.cons.inj h').1

theorem eq_hdF (x : Word I) : x = hdF (tlW x) (hdW x) := by
  obtain ⟨l, hl⟩ := x
  cases l with
  | nil => exact absurd rfl hl
  | cons a t => rfl

theorem tlW_hdF (z : List I) (y : I) : tlW (hdF z y) = z := rfl

theorem hdW_hdF (z : List I) (y : I) : hdW (hdF z y) = y := rfl

theorem word_induction {P : Word I → Prop} (h1 : ∀ x, P (oneW x))
    (h2 : ∀ x w', P w' → P (consW x w')) : ∀ w, P w := by
  rintro ⟨l, hl⟩
  induction l with
  | nil => exact absurd rfl hl
  | cons a t ih =>
    by_cases ht : t = []
    · subst ht
      exact h1 a
    · exact h2 a ⟨t, ht⟩ (ih ht)

theorem mapDomain_hdF_apply [DecidableEq I] {K : Type*} [AddCommMonoid K] (z : List I) (v : I →₀ K) (x : Word I) :
    Finsupp.mapDomain (hdF z) v x = if tlW x = z then v (hdW x) else 0 := by
  by_cases h : tlW x = z
  · rw [if_pos h]
    have hx : x = hdF z (hdW x) := by
      conv_lhs => rw [eq_hdF x]
      rw [h]
    conv_lhs => rw [hx]
    exact Finsupp.mapDomain_apply (hdF_inj z) v (hdW x)
  · rw [if_neg h]
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨y, hy⟩
    apply h
    rw [← hy]
    rfl

end Heads

section Dfun

variable (R : CommRingData.{u}) {I : Type u} [DecidableEq I] (deg : I → ℤ) (d : ℤ)

def insF (u z : List I) (y : I) : Word I := ⟨u ++ [y] ++ z, middle_ne_nil u z y⟩

omit [DecidableEq I] in
theorem insF_inj (u z : List I) : Function.Injective (insF u z) := by
  intro y y' h
  have h' : u ++ [y] ++ z = u ++ [y'] ++ z := congrArg Subtype.val h
  simpa using h'

def termD (b : MultilinearFamily R I deg d) (tr : List I × Word I × List I) : FreeMod R (Word I) :=
  FreeMod.smul R (signR R (d * degList deg tr.1))
    (FreeMod.extend R (fun y => FreeMod.basis R (insF tr.1 tr.2.2 y)) (b.map tr.2.1))

def Dfun (b : MultilinearFamily R I deg d) (w : Word I) : FreeMod R (Word I) :=
  FreeMod.sumList R ((triples w.1).map (termD R deg d b))

noncomputable def betaF (b : MultilinearFamily R I deg d) (v : Word I) : I →₀ R.Carrier :=
  toF R (b.map v)

theorem lc_single_eq_mapDomain {α β : Type*} {K : Type*} [Semiring K] (f : α → β) (v : α →₀ K) :
    Finsupp.linearCombination K (fun a => Finsupp.single (f a) (1 : K)) v = Finsupp.mapDomain f v := by
  simp [Finsupp.linearCombination_apply, Finsupp.mapDomain]

theorem toF_termD (b : MultilinearFamily R I deg d) (tr : List I × Word I × List I) :
    toF R (termD R deg d b tr) =
      signR R (d * degList deg tr.1) • Finsupp.mapDomain (insF tr.1 tr.2.2) (betaF R deg d b tr.2.1) := by
  unfold termD
  rw [toF_smul, toF_extend]
  congr 1
  simp only [toF_basis]
  exact lc_single_eq_mapDomain _ _

theorem toF_Dfun (b : MultilinearFamily R I deg d) (w : Word I) :
    toF R (Dfun R deg d b w) = ((triples w.1).map (fun tr => toF R (termD R deg d b tr))).sum := by
  unfold Dfun
  rw [toF_sumList, List.map_map]
  rfl

end Dfun

section Recursion

variable (R : CommRingData.{u}) {I : Type u} [DecidableEq I] (deg : I → ℤ) (d : ℤ)

noncomputable def Pf (b : MultilinearFamily R I deg d) (l : List I) : Word I →₀ R.Carrier :=
  ((prefixesNonempty l).map (fun c => Finsupp.mapDomain (hdF c.2) (betaF R deg d b c.1))).sum

theorem Pf_apply (b : MultilinearFamily R I deg d) (l : List I) (x : Word I) :
    Pf R deg d b l x = ((prefixesNonempty l).map
      (fun c => if tlW x = c.2 then betaF R deg d b c.1 (hdW x) else 0)).sum := by
  unfold Pf
  rw [lsum_apply, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  exact mapDomain_hdF_apply c.2 _ x

omit [DecidableEq I] in
theorem triples_cons (x : I) (rest : List I) :
    triples (x :: rest) =
      (prefixesNonempty (x :: rest)).map (fun p => ([], p.1, p.2)) ++
        (triples rest).map (fun t => (x :: t.1, t.2.1, t.2.2)) := rfl

theorem toF_prefix_part (b : MultilinearFamily R I deg d) (l : List I) :
    (((prefixesNonempty l).map (fun p => (([] : List I), p.1, p.2))).map
      (fun tr => toF R (termD R deg d b tr))).sum = Pf R deg d b l := by
  unfold Pf
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  rw [Function.comp_apply, toF_termD]
  simp only [degList, mul_zero, signR_zero, one_smul]
  rfl

theorem termD_shift (b : MultilinearFamily R I deg d) (x : I) (t : List I × Word I × List I) :
    toF R (termD R deg d b (x :: t.1, t.2.1, t.2.2)) =
      signR R (d * deg x) • Finsupp.mapDomain (consW x) (toF R (termD R deg d b t)) := by
  rw [toF_termD, toF_termD, Finsupp.mapDomain_smul]
  have h1 : Finsupp.mapDomain (consW x) (Finsupp.mapDomain (insF t.1 t.2.2) (betaF R deg d b t.2.1)) =
      Finsupp.mapDomain (insF (x :: t.1) t.2.2) (betaF R deg d b t.2.1) := by
    rw [← Finsupp.mapDomain_comp]
    rfl
  rw [h1, smul_smul, ← signR_add]
  congr 2
  simp only [degList]
  ring

theorem toF_shift (b : MultilinearFamily R I deg d) (x : I)
    (T : List (List I × Word I × List I)) :
    (T.map (fun t => toF R (termD R deg d b (x :: t.1, t.2.1, t.2.2)))).sum =
      signR R (d * deg x) • Finsupp.mapDomain (consW x)
        ((T.map (fun t => toF R (termD R deg d b t))).sum) := by
  induction T with
  | nil => simp
  | cons t T ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih, termD_shift,
      Finsupp.mapDomain_add, smul_add]

theorem toF_Dfun_oneW (b : MultilinearFamily R I deg d) (x : I) :
    toF R (Dfun R deg d b (oneW x)) = Pf R deg d b [x] := by
  rw [toF_Dfun]
  show ((triples [x]).map _).sum = _
  rw [triples_cons, List.map_append, List.sum_append, toF_prefix_part]
  simp [triples]

theorem toF_Dfun_consW (b : MultilinearFamily R I deg d) (x : I) (w' : Word I) :
    toF R (Dfun R deg d b (consW x w')) = Pf R deg d b (x :: w'.1) +
      signR R (d * deg x) • Finsupp.mapDomain (consW x) (toF R (Dfun R deg d b w')) := by
  rw [toF_Dfun, toF_Dfun]
  show ((triples (x :: w'.1)).map _).sum = _
  rw [triples_cons, List.map_append, List.sum_append, toF_prefix_part, List.map_map]
  congr 1
  have := toF_shift R deg d b x (triples w'.1)
  simpa [Function.comp_def] using this

end Recursion

section Matrix

variable (R : CommRingData.{u}) {I : Type u} [DecidableEq I] (deg : I → ℤ) (d : ℤ)

theorem sum_prefixes_unique {K : Type*} [AddCommMonoid K] (l : List I) (v : Word I) (t : List I)
    (h : v.1 ++ t = l) (g : Word I → K) :
    ((prefixesNonempty l).map (fun c => if t = c.2 then g c.1 else 0)).sum = g v := by
  refine sum_ite_unique (prefixesNonempty l) (nodup_prefixes l) (v, t) ((mem_prefixes l v t).mpr h)
    (fun c => t = c.2) ?_ rfl (fun c => g c.1)
  intro c hc hct
  have h1 := (mem_prefixes l c.1 c.2).mp hc
  rw [← hct, ← h] at h1
  exact Prod.ext (word_ext (List.append_cancel_right h1)) hct.symm

theorem sum_prefixes_none {K : Type*} [AddCommMonoid K] (l : List I) (t : List I)
    (h : ∀ v : Word I, v.1 ++ t ≠ l) (g : Word I → K) :
    ((prefixesNonempty l).map (fun c => if t = c.2 then g c.1 else 0)).sum = 0 := by
  apply List.sum_eq_zero
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨c, hc, rfl⟩ := hx
  rw [if_neg]
  intro hct
  apply h c.1
  rw [hct]
  exact (mem_prefixes l c.1 c.2).mp hc

theorem sum_splits_unique {K : Type*} [AddCommMonoid K] (l : List I) (a q : Word I)
    (h : a.1 ++ q.1 = l) (g : Word I → K) :
    ((splits l).map (fun c => if c.2 = q then g c.1 else 0)).sum = g a := by
  refine sum_ite_unique (splits l) (nodup_splits l) (a, q) ((mem_splits l a q).mpr h)
    (fun c => c.2 = q) ?_ rfl (fun c => g c.1)
  intro c hc hcq
  have h1 := (mem_splits l c.1 c.2).mp hc
  rw [hcq, ← h] at h1
  exact Prod.ext (word_ext (List.append_cancel_right h1)) hcq

omit [DecidableEq I] in
theorem hdW_catW (p q : Word I) : hdW (catW p q) = hdW p := by
  obtain ⟨l, hl⟩ := p
  cases l with
  | nil => exact absurd rfl hl
  | cons a t => rfl

omit [DecidableEq I] in
theorem tlW_catW (p q : Word I) : tlW (catW p q) = tlW p ++ q.1 := by
  obtain ⟨l, hl⟩ := p
  cases l with
  | nil => exact absurd rfl hl
  | cons a t => rfl

theorem Pf_oneW (b : MultilinearFamily R I deg d) (w : Word I) (y : I) :
    Pf R deg d b w.1 (oneW y) = betaF R deg d b w y := by
  rw [Pf_apply]
  exact sum_prefixes_unique w.1 w [] (List.append_nil _) (fun v => betaF R deg d b v y)

theorem Pf_RC (b : MultilinearFamily R I deg d) (w p q : Word I) :
    Pf R deg d b w.1 (catW p q) =
      ((splits w.1).map (fun c => if c.2 = q then Pf R deg d b c.1.1 p else 0)).sum := by
  rw [Pf_apply, tlW_catW, hdW_catW]
  by_cases h : ∃ v : Word I, v.1 ++ (tlW p ++ q.1) = w.1
  · obtain ⟨v, hv⟩ := h
    rw [sum_prefixes_unique w.1 v _ hv (fun v => betaF R deg d b v (hdW p))]
    let a : Word I := ⟨v.1 ++ tlW p, fun h => v.2 (List.append_eq_nil_iff.mp h).1⟩
    have ha : a.1 ++ q.1 = w.1 := by
      rw [← hv]
      simp [a]
    rw [sum_splits_unique w.1 a q ha (fun a => Pf R deg d b a.1 p)]
    show _ = Pf R deg d b (v.1 ++ tlW p) p
    rw [Pf_apply]
    rw [sum_prefixes_unique (v.1 ++ tlW p) v (tlW p) rfl (fun v => betaF R deg d b v (hdW p))]
  · rw [sum_prefixes_none w.1 _ (fun v hv => h ⟨v, hv⟩) (fun v => betaF R deg d b v (hdW p))]
    symm
    apply List.sum_eq_zero
    intro x hx
    rw [List.mem_map] at hx
    obtain ⟨c, hc, rfl⟩ := hx
    by_cases hcq : c.2 = q
    · rw [if_pos hcq, Pf_apply]
      refine sum_prefixes_none _ _ ?_ (fun v => betaF R deg d b v (hdW p))
      intro v hv
      apply h
      refine ⟨v, ?_⟩
      have h1 := (mem_splits w.1 c.1 c.2).mp hc
      rw [hcq] at h1
      rw [← h1, ← hv]
      simp
    · rw [if_neg hcq]

end Matrix

section CLAm

variable (R : CommRingData.{u}) {I : Type u} [DecidableEq I] (deg : I → ℤ) (d : ℤ)

noncomputable def Am (b : MultilinearFamily R I deg d) (w x : Word I) : R.Carrier :=
  toF R (Dfun R deg d b w) x

noncomputable def Pm (b : MultilinearFamily R I deg d) (w x : Word I) : R.Carrier :=
  Pf R deg d b w.1 x

noncomputable def MDf (b : MultilinearFamily R I deg d) (x : I) (a : Word I) : Word I →₀ R.Carrier :=
  Finsupp.mapDomain (consW x) (toF R (Dfun R deg d b a))

def Tf (M : Word I → Word I → R.Carrier) (p q : Word I) (c : Word I × Word I) : R.Carrier :=
  (if c.2 = q then M c.1 p else 0) + signR R (d * degWord deg c.1) * (if c.1 = p then M c.2 q else 0)

omit [DecidableEq I] in
theorem word_cases (w : Word I) : (∃ x, w = oneW x) ∨ ∃ x w', w = consW x w' :=
  word_induction (P := fun w => (∃ x, w = oneW x) ∨ ∃ x w', w = consW x w') (fun x => Or.inl ⟨x, rfl⟩) (fun x w' _ => Or.inr ⟨x, w', rfl⟩) w

omit [DecidableEq I] in
theorem consW_injective (x : I) : Function.Injective (consW x) := fun _ _ h => (consW_inj h).2

omit [DecidableEq I] in
theorem oneW_inj {x y : I} (h : oneW x = oneW y) : x = y := by
  have h' : [x] = [y] := congrArg Subtype.val h
  exact (List.cons.inj h').1

theorem mapDomain_consW_cons {K : Type*} [AddCommMonoid K] (x y0 : I) (t : Word I) (v : Word I →₀ K) :
    Finsupp.mapDomain (consW x) v (consW y0 t) = if y0 = x then v t else 0 := by
  by_cases h : y0 = x
  · subst h
    rw [if_pos rfl]
    exact Finsupp.mapDomain_apply (consW_injective y0) v t
  · rw [if_neg h]
    apply Finsupp.mapDomain_of_notMem_range
    rintro ⟨u, hu⟩
    exact h (consW_inj hu).1.symm

omit [DecidableEq I] in
theorem mapDomain_consW_one {K : Type*} [AddCommMonoid K] (x y0 : I) (v : Word I →₀ K) :
    Finsupp.mapDomain (consW x) v (oneW y0) = 0 := by
  apply Finsupp.mapDomain_of_notMem_range
  rintro ⟨u, hu⟩
  exact consW_ne_oneW hu

theorem Am_oneW (b : MultilinearFamily R I deg d) (x0 : I) (y : Word I) :
    Am R deg d b (oneW x0) y = Pm R deg d b (oneW x0) y := by
  unfold Am Pm
  rw [toF_Dfun_oneW]
  rfl

theorem Am_consW (b : MultilinearFamily R I deg d) (x0 : I) (w' y : Word I) :
    Am R deg d b (consW x0 w') y = Pm R deg d b (consW x0 w') y +
      signR R (d * deg x0) * MDf R deg d b x0 w' y := by
  unfold Am Pm MDf
  rw [toF_Dfun_consW, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  rfl

theorem Am_proj (b : MultilinearFamily R I deg d) (w : Word I) (y : I) :
    Am R deg d b w (oneW y) = betaF R deg d b w y := by
  rcases word_cases w with ⟨x0, rfl⟩ | ⟨x0, w', rfl⟩
  · rw [Am_oneW]
    exact Pf_oneW R deg d b (oneW x0) y
  · rw [Am_consW]
    have : MDf R deg d b x0 w' (oneW y) = 0 := mapDomain_consW_one _ _ _
    rw [this, mul_zero, add_zero]
    exact Pf_oneW R deg d b (consW x0 w') y

omit [DecidableEq I] in
theorem splits_consW (x : I) (w' : Word I) :
    splits (consW x w').1 = (oneW x, w') :: (splits w'.1).map (fun c => (consW x c.1, c.2)) := by
  obtain ⟨l, hl⟩ := w'
  cases l with
  | nil => exact absurd rfl hl
  | cons y rest => rfl

end CLAm

section QId

variable (R : CommRingData.{u}) {I : Type u} [DecidableEq I] (deg : I → ℤ) (d : ℤ)

omit [DecidableEq I] in
theorem degWord_consW (x : I) (w : Word I) : degWord deg (consW x w) = deg x + degWord deg w := rfl

omit [DecidableEq I] in
theorem degWord_oneW (x : I) : degWord deg (oneW x) = deg x + 0 := rfl

theorem MDf_consW (b : MultilinearFamily R I deg d) (x y0 : I) (a t : Word I) :
    MDf R deg d b x a (consW y0 t) = if y0 = x then Am R deg d b a t else 0 := by
  unfold MDf Am
  rw [mapDomain_consW_cons]

theorem MDf_oneW (b : MultilinearFamily R I deg d) (x y0 : I) (a : Word I) :
    MDf R deg d b x a (oneW y0) = 0 := by
  unfold MDf
  exact mapDomain_consW_one _ _ _

theorem Q_id (b : MultilinearFamily R I deg d) (x : I) (w' : Word I)
    (IH : ∀ p q, Am R deg d b w' (catW p q) =
      ((splits w'.1).map (Tf R deg d (Am R deg d b) p q)).sum) (p q : Word I) :
    signR R (d * deg x) * MDf R deg d b x w' (catW p q) =
      signR R (d * deg x) * (if oneW x = p then Am R deg d b w' q else 0) +
      ((splits w'.1).map (fun c => (if c.2 = q then signR R (d * deg x) * MDf R deg d b x c.1 p else 0) +
          signR R (d * degWord deg (consW x c.1)) *
            (if consW x c.1 = p then Am R deg d b c.2 q else 0))).sum := by
  rcases word_cases p with ⟨y0, rfl⟩ | ⟨y0, p', rfl⟩
  · have e1 : catW (oneW y0) q = consW y0 q := rfl
    rw [e1, MDf_consW]
    have hz : ((splits w'.1).map (fun c => (if c.2 = q then signR R (d * deg x) * MDf R deg d b x c.1 (oneW y0) else 0) +
          signR R (d * degWord deg (consW x c.1)) *
            (if consW x c.1 = oneW y0 then Am R deg d b c.2 q else 0))).sum = 0 := by
      apply List.sum_eq_zero
      intro t ht
      rw [List.mem_map] at ht
      obtain ⟨c, _, rfl⟩ := ht
      rw [MDf_oneW, if_neg consW_ne_oneW]
      simp
    rw [hz, add_zero]
    by_cases hxy : y0 = x
    · subst hxy
      rw [if_pos rfl, if_pos rfl]
    · rw [if_neg hxy, if_neg (fun h => hxy (oneW_inj h).symm)]
  · have e1 : catW (consW y0 p') q = consW y0 (catW p' q) := rfl
    have hone : (if oneW x = consW y0 p' then Am R deg d b w' q else 0) = 0 :=
      if_neg (fun h => consW_ne_oneW h.symm)
    rw [e1, MDf_consW, hone, mul_zero, zero_add]
    by_cases hxy : y0 = x
    · subst hxy
      rw [if_pos rfl, IH, ← List.sum_map_mul_left]
      congr 1
      apply List.map_congr_left
      intro c _
      unfold Tf
      rw [MDf_consW, if_pos rfl, degWord_consW,
        show d * (deg y0 + degWord deg c.1) = d * deg y0 + d * degWord deg c.1 by ring, signR_add]
      have hc : (consW y0 c.1 = consW y0 p') ↔ c.1 = p' :=
        ⟨fun h => (consW_inj h).2, fun h => by rw [h]⟩
      by_cases h1 : c.2 = q <;> by_cases h2 : c.1 = p' <;>
        simp [h1, h2, hc] <;> ring
    · rw [if_neg hxy, mul_zero]
      symm
      apply List.sum_eq_zero
      intro t ht
      rw [List.mem_map] at ht
      obtain ⟨c, _, rfl⟩ := ht
      have hne : ¬ consW x c.1 = consW y0 p' := fun h => hxy (consW_inj h).1.symm
      rw [MDf_consW, if_neg hxy, if_neg hne]
      simp

end QId

section AmCL

variable (R : CommRingData.{u}) {I : Type u} [DecidableEq I] (deg : I → ℤ) (d : ℤ)

theorem Am_CL (b : MultilinearFamily R I deg d) : CL R deg d (Am R deg d b) := by
  have key : ∀ w : Word I, ∀ p q, Am R deg d b w (catW p q) =
      ((splits w.1).map (Tf R deg d (Am R deg d b) p q)).sum := by
    refine word_induction ?_ ?_
    · intro x p q
      rw [Am_oneW]
      unfold Pm
      rw [Pf_RC]
      have hs : splits (oneW x).1 = [] := rfl
      rw [hs]
      rfl
    · intro x w' ih p q
      have hP : Pm R deg d b (consW x w') (catW p q) =
          (if w' = q then Pm R deg d b (oneW x) p else 0) +
          ((splits w'.1).map (fun c => if c.2 = q then Pm R deg d b (consW x c.1) p else 0)).sum := by
        unfold Pm
        rw [Pf_RC, splits_consW, List.map_cons, List.sum_cons, List.map_map]
        rfl
      rw [Am_consW, hP, Q_id R deg d b x w' ih p q, splits_consW, List.map_cons, List.sum_cons,
        List.map_map]
      have hsum : ((splits w'.1).map ((Tf R deg d (Am R deg d b) p q) ∘
            (fun c => (consW x c.1, c.2)))).sum =
          ((splits w'.1).map (fun c => if c.2 = q then Pm R deg d b (consW x c.1) p else 0)).sum +
          ((splits w'.1).map (fun c => (if c.2 = q then signR R (d * deg x) * MDf R deg d b x c.1 p else 0) +
            signR R (d * degWord deg (consW x c.1)) *
              (if consW x c.1 = p then Am R deg d b c.2 q else 0))).sum := by
        rw [← List.sum_map_add]
        congr 1
        apply List.map_congr_left
        intro c _
        unfold Tf
        simp only [Function.comp_apply]
        rw [Am_consW]
        split_ifs <;> ring
      have hone : Tf R deg d (Am R deg d b) p q (oneW x, w') =
          (if w' = q then Pm R deg d b (oneW x) p else 0) +
            signR R (d * deg x) * (if oneW x = p then Am R deg d b w' q else 0) := by
        unfold Tf
        simp only
        rw [Am_oneW, degWord_oneW, add_zero]
      rw [hsum, hone]
      ring
  exact fun w p q => key w p q

end AmCL

section Uniq

variable (R : CommRingData.{u}) {I : Type u} [DecidableEq I] (deg : I → ℤ) (d : ℤ)

theorem list_sum_sub {γ : Type*} {K : Type*} [AddCommGroup K] (L : List γ) (f g : γ → K) :
    (L.map (fun c => f c - g c)).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a rest ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
    abel

theorem CL_sub (M N : Word I → Word I → R.Carrier) (hM : CL R deg d M) (hN : CL R deg d N) :
    CL R deg d (fun w x => M w x - N w x) := by
  intro w p q
  show M w (catW p q) - N w (catW p q) = _
  rw [hM, hN, ← list_sum_sub]
  congr 1
  apply List.map_congr_left
  intro c _
  split_ifs <;> ring

theorem CL_unique (M : Word I → Word I → R.Carrier) (hM : CL R deg d M)
    (hproj : ∀ w y, M w (oneW y) = 0) : ∀ w x, M w x = 0 := by
  suffices h : ∀ n, ∀ x : Word I, x.1.length = n → ∀ w, M w x = 0 from
    fun w x => h _ x rfl w
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx w
    obtain ⟨xl, hxne⟩ := x
    cases xl with
    | nil => exact absurd rfl hxne
    | cons x0 xs =>
      by_cases hxs : xs = []
      · subst hxs
        exact hproj w x0
      · have hx' : (⟨x0 :: xs, hxne⟩ : Word I) = catW (oneW x0) ⟨xs, hxs⟩ := rfl
        rw [hx', hM]
        apply List.sum_eq_zero
        intro t ht
        rw [List.mem_map] at ht
        obtain ⟨c, _, rfl⟩ := ht
        have h1 : (if c.2 = (⟨xs, hxs⟩ : Word I) then M c.1 (oneW x0) else 0) = 0 := by
          split_ifs
          · exact hproj _ _
          · rfl
        have h2 : (if c.1 = oneW x0 then M c.2 ⟨xs, hxs⟩ else 0) = 0 := by
          split_ifs
          · apply ih xs.length _ _ rfl
            have : (x0 :: xs).length = n := hx
            simp at this
            omega
          · rfl
        rw [h1, h2, mul_zero, add_zero]

theorem coder_unique (F G : Word I → FreeMod R (Word I))
    (hF : CL R deg d (fun w x => toF R (F w) x)) (hG : CL R deg d (fun w x => toF R (G w) x))
    (hproj : ∀ w y, toF R (F w) (oneW y) = toF R (G w) (oneW y)) : ∀ w, F w = G w := by
  intro w
  apply toF_inj
  apply Finsupp.ext
  intro x
  have := CL_unique R deg d _ (CL_sub R deg d _ _ hF hG) (fun w y => sub_eq_zero.mpr (hproj w y)) w x
  exact sub_eq_zero.mp this

end Uniq

section Part2

variable (R : CommRingData.{u}) {I : Type u} [DecidableEq I] (deg : I → ℤ) (d : ℤ)

omit [DecidableEq I] in
theorem mem_triples : ∀ (l : List I) (tr : List I × Word I × List I),
    tr ∈ triples l → tr.1 ++ tr.2.1.1 ++ tr.2.2 = l
  | [], tr, h => absurd h List.not_mem_nil
  | x :: rest, tr, h => by
    rw [triples_cons, List.mem_append] at h
    rcases h with h | h
    · rw [List.mem_map] at h
      obtain ⟨c, hc, rfl⟩ := h
      exact (mem_prefixes (x :: rest) c.1 c.2).mp hc
    · rw [List.mem_map] at h
      obtain ⟨t, ht, rfl⟩ := h
      have := mem_triples rest t ht
      simp only [List.cons_append]
      rw [this]

omit [DecidableEq I] in
theorem degList_append (a b : List I) : degList deg (a ++ b) = degList deg a + degList deg b := by
  induction a with
  | nil => simp [degList]
  | cons x rest ih => simp only [List.cons_append, degList, ih]; ring

theorem Dfun_isDeg (b : MultilinearFamily R I deg d) (w u : Word I)
    (h : FreeMod.coeff R (Dfun R deg d b w) u ≠ R.zero) :
    degWord deg u = degWord deg w + d := by
  have h' : toF R (Dfun R deg d b w) u ≠ 0 := by
    rw [toF_apply]
    exact h
  rw [toF_Dfun, lsum_apply] at h'
  have hex : ∃ tr ∈ triples w.1, toF R (termD R deg d b tr) u ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply h'
    apply List.sum_eq_zero
    intro t ht
    rw [List.mem_map] at ht
    obtain ⟨f, hf, rfl⟩ := ht
    rw [List.mem_map] at hf
    obtain ⟨tr, htr, rfl⟩ := hf
    exact hcon tr htr
  obtain ⟨tr, htr, hne⟩ := hex
  rw [toF_termD, Finsupp.smul_apply] at hne
  have hne2 : Finsupp.mapDomain (insF tr.1 tr.2.2) (betaF R deg d b tr.2.1) u ≠ 0 := by
    intro h0
    apply hne
    rw [h0, smul_zero]
  have hsupp : u ∈ (Finsupp.mapDomain (insF tr.1 tr.2.2) (betaF R deg d b tr.2.1)).support :=
    Finsupp.mem_support_iff.mpr hne2
  obtain ⟨y, hy, hyu⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hsupp)
  have hy' : betaF R deg d b tr.2.1 y ≠ 0 := Finsupp.mem_support_iff.mp hy
  have hdy : deg y = degWord deg tr.2.1 + d := by
    apply b.isDeg tr.2.1 y
    unfold betaF at hy'
    rw [toF_apply] at hy'
    exact hy'
  have hw := mem_triples w.1 tr htr
  have hu : u.1 = tr.1 ++ [y] ++ tr.2.2 := by
    rw [← hyu]
    rfl
  show degList deg u.1 = degList deg w.1 + d
  rw [hu, ← hw]
  simp only [degList_append, degList]
  have : degWord deg tr.2.1 = degList deg tr.2.1.1 := rfl
  rw [this] at hdy
  rw [hdy]
  ring

def lenOne (R : CommRingData.{u}) (u : Word I) : FreeMod R I :=
  match u with
  | ⟨[y], _⟩ => FreeMod.basis R y
  | _ => FreeMod.zero R

omit [DecidableEq I] in
theorem toF_lenOne [DecidableEq I] (R : CommRingData.{u}) (u : Word I) (y : I) :
    toF R (lenOne R u) y = if u = oneW y then 1 else 0 := by
  obtain ⟨l, hl⟩ := u
  rcases l with _ | ⟨a, _ | ⟨b, t⟩⟩
  · exact absurd rfl hl
  · show toF R (FreeMod.basis R a) y = _
    rw [toF_basis, Finsupp.single_apply]
    by_cases h : a = y
    · subst h
      rw [if_pos rfl]
      exact (if_pos rfl).symm
    · rw [if_neg h]
      exact (if_neg (fun h' => h (oneW_inj h'))).symm
  · show toF R (FreeMod.zero R) y = _
    rw [toF_zero, if_neg]
    · rfl
    · intro h'
      have := congrArg (fun w : Word I => w.1.length) h'
      simp [oneW] at this

noncomputable def projF (R : CommRingData.{u}) (x : FreeMod R (Word I)) : FreeMod R I :=
  FreeMod.extend R (lenOne R) x

theorem toF_projF (R : CommRingData.{u}) (x : FreeMod R (Word I)) (y : I) :
    toF R (projF R x) y = toF R x (oneW y) := by
  unfold projF
  rw [toF_extend]
  refine (lc_apply_point _ _ _ (oneW y) 1 ?_).trans (mul_one _)
  intro u
  exact toF_lenOne R u y

noncomputable def MFofCoderiv (D : Coderiv R I deg d) : MultilinearFamily R I deg d :=
  ⟨fun w => projF R (D.endo.fn w), fun w y h => by
    have h1 : FreeMod.coeff R (projF R (D.endo.fn w)) y = FreeMod.coeff R (D.endo.fn w) (oneW y) := by
      rw [← toF_apply, toF_projF, toF_apply]
    rw [h1] at h
    have := D.endo.isDeg w (oneW y) h
    rw [degWord_oneW] at this
    omega⟩

def CoderivOfMF (b : MultilinearFamily R I deg d) : Coderiv R I deg d :=
  ⟨⟨Dfun R deg d b, Dfun_isDeg R deg d b⟩,
    (IsCoder_iff R deg d (Dfun R deg d b) (Dfun_isDeg R deg d b)).mpr (Am_CL R deg d b)⟩

theorem CoderivOfMF_MFofCoderiv (D : Coderiv R I deg d) :
    CoderivOfMF R deg d (MFofCoderiv R deg d D) = D := by
  have hG := (IsCoder_iff R deg d D.endo.fn D.endo.isDeg).mp D.isCoder
  have hfn := coder_unique R deg d (Dfun R deg d (MFofCoderiv R deg d D)) D.endo.fn
    (Am_CL R deg d (MFofCoderiv R deg d D)) hG (by
      intro w y
      have := Am_proj R deg d (MFofCoderiv R deg d D) w y
      unfold Am at this
      rw [this]
      show toF R (projF R (D.endo.fn w)) y = _
      rw [toF_projF])
  obtain ⟨⟨fn, hdeg⟩, hc⟩ := D
  have hf : Dfun R deg d (MFofCoderiv R deg d ⟨⟨fn, hdeg⟩, hc⟩) = fn := funext hfn
  show (⟨⟨Dfun R deg d (MFofCoderiv R deg d ⟨⟨fn, hdeg⟩, hc⟩), _⟩, _⟩ : Coderiv R I deg d) =
    ⟨⟨fn, hdeg⟩, hc⟩
  congr

theorem MFofCoderiv_CoderivOfMF (b : MultilinearFamily R I deg d) :
    MFofCoderiv R deg d (CoderivOfMF R deg d b) = b := by
  obtain ⟨map, hdeg⟩ := b
  show (⟨fun w => projF R (Dfun R deg d ⟨map, hdeg⟩ w), _⟩ : MultilinearFamily R I deg d) =
    ⟨map, hdeg⟩
  have hm : (fun w => projF R (Dfun R deg d ⟨map, hdeg⟩ w)) = map := by
    funext w
    apply toF_inj
    apply Finsupp.ext
    intro y
    rw [toF_projF]
    exact Am_proj R deg d ⟨map, hdeg⟩ w y
  congr

theorem part2 : ∃ e : Coderiv R I deg d ≃ MultilinearFamily R I deg d,
    ∀ (D : Coderiv R I deg d) (w : Word I) (y : I),
      FreeMod.coeff R ((e D).map w) y =
        FreeMod.coeff R (D.endo.fn w) ⟨[y], List.cons_ne_nil _ _⟩ := by
  refine ⟨⟨MFofCoderiv R deg d, CoderivOfMF R deg d, ?_, ?_⟩, ?_⟩
  · intro D
    exact CoderivOfMF_MFofCoderiv R deg d D
  · intro b
    exact MFofCoderiv_CoderivOfMF R deg d b
  · intro D w y
    show FreeMod.coeff R (projF R (D.endo.fn w)) y = _
    rw [← toF_apply, toF_projF, toF_apply]
    rfl

end Part2

section Ops

open scoped TensorProduct

variable (R : CommRingData.{u}) (I : Type u)

abbrev VK := Word I →₀ R.Carrier

abbrev VVK := (Word I × Word I) →₀ R.Carrier

noncomputable def Ee : (VK R I ⊗[R.Carrier] VK R I) ≃ₗ[R.Carrier] VVK R I :=
  finsuppTensorFinsupp' R.Carrier (Word I) (Word I)

noncomputable def cj (X : Module.End R.Carrier (VK R I ⊗[R.Carrier] VK R I)) :
    Module.End R.Carrier (VVK R I) :=
  (Ee R I).toLinearMap ∘ₗ X ∘ₗ (Ee R I).symm.toLinearMap

theorem cj_mul (X Y : Module.End R.Carrier (VK R I ⊗[R.Carrier] VK R I)) :
    cj R I X * cj R I Y = cj R I (X * Y) := by
  apply LinearMap.ext
  intro x
  simp [cj, Module.End.mul_apply]

theorem cj_add (X Y : Module.End R.Carrier (VK R I ⊗[R.Carrier] VK R I)) :
    cj R I (X + Y) = cj R I X + cj R I Y := by
  apply LinearMap.ext
  intro x
  simp [cj]

theorem cj_zero : cj R I 0 = 0 := by
  apply LinearMap.ext
  intro x
  simp [cj]

theorem Ee_tmul_single (u : VK R I) (b : Word I) :
    Ee R I (u ⊗ₜ[R.Carrier] Finsupp.single b 1) = Finsupp.mapDomain (fun x => (x, b)) u := by
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [TensorProduct.add_tmul, map_add, hf, hg, Finsupp.mapDomain_add]
  | single a r =>
    unfold Ee
    rw [finsuppTensorFinsupp'_single_tmul_single, Finsupp.mapDomain_single, mul_one]

theorem Ee_single_tmul (a : Word I) (v : VK R I) :
    Ee R I (Finsupp.single a 1 ⊗ₜ[R.Carrier] v) = Finsupp.mapDomain (fun y => (a, y)) v := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [TensorProduct.tmul_add, map_add, hf, hg, Finsupp.mapDomain_add]
  | single b r =>
    unfold Ee
    rw [finsuppTensorFinsupp'_single_tmul_single, Finsupp.mapDomain_single, one_mul]

theorem Ee_symm_single (c : Word I × Word I) :
    (Ee R I).symm (Finsupp.single c 1) =
      Finsupp.single c.1 1 ⊗ₜ[R.Carrier] Finsupp.single c.2 1 := by
  unfold Ee
  have := finsuppTensorFinsupp'_symm_single_eq_single_one_tmul R.Carrier (Word I) (Word I) c 1
  simpa using this

noncomputable def TLo (T : Module.End R.Carrier (VK R I)) : Module.End R.Carrier (VVK R I) :=
  cj R I (TensorProduct.map T LinearMap.id)

noncomputable def TRo (σ T : Module.End R.Carrier (VK R I)) : Module.End R.Carrier (VVK R I) :=
  cj R I (TensorProduct.map σ T)

noncomputable def sigO (s : Word I → R.Carrier) : Module.End R.Carrier (VK R I) :=
  Finsupp.linearCombination R.Carrier (fun a => s a • Finsupp.single a 1)

theorem TLo_single (T : Module.End R.Carrier (VK R I)) (c : Word I × Word I) :
    TLo R I T (Finsupp.single c 1) =
      Finsupp.mapDomain (fun x => (x, c.2)) (T (Finsupp.single c.1 1)) := by
  unfold TLo cj
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [Ee_symm_single, TensorProduct.map_tmul, LinearMap.id_apply, Ee_tmul_single]

theorem TRo_sigO_single (s : Word I → R.Carrier) (T : Module.End R.Carrier (VK R I))
    (c : Word I × Word I) :
    TRo R I (sigO R I s) T (Finsupp.single c 1) =
      s c.1 • Finsupp.mapDomain (fun y => (c.1, y)) (T (Finsupp.single c.2 1)) := by
  unfold TRo cj
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [Ee_symm_single, TensorProduct.map_tmul]
  have h : sigO R I s (Finsupp.single c.1 1) = s c.1 • Finsupp.single c.1 1 := by
    unfold sigO
    rw [Finsupp.linearCombination_single, one_smul]
  rw [h, ← TensorProduct.smul_tmul', map_smul, Ee_single_tmul]

theorem eq_of_basis {α M : Type*} [AddCommMonoid M] [Module R.Carrier M]
    (L1 L2 : (α →₀ R.Carrier) →ₗ[R.Carrier] M)
    (h : ∀ a, L1 (Finsupp.single a 1) = L2 (Finsupp.single a 1)) : L1 = L2 := by
  apply Finsupp.lhom_ext
  intro a r
  rw [← Finsupp.smul_single_one, map_smul, map_smul, h a]

theorem lc_single_self {α M : Type*} [AddCommMonoid M] [Module R.Carrier M]
    (L : (α →₀ R.Carrier) →ₗ[R.Carrier] M) :
    Finsupp.linearCombination R.Carrier (fun a => L (Finsupp.single a 1)) = L := by
  apply eq_of_basis
  intro a
  rw [Finsupp.linearCombination_single, one_smul]

end Ops

section Ops2

open scoped TensorProduct

variable (R : CommRingData.{u}) (I : Type u) [DecidableEq I]

noncomputable def Dop (F : Word I → FreeMod R (Word I)) : Module.End R.Carrier (VK R I) :=
  Finsupp.linearCombination R.Carrier (fun w => toF R (F w))

noncomputable def Dlt : VK R I →ₗ[R.Carrier] VVK R I :=
  Finsupp.linearCombination R.Carrier (fun w => toF R (deconcat R w))

theorem Dop_single (F : Word I → FreeMod R (Word I)) (w : Word I) :
    Dop R I F (Finsupp.single w 1) = toF R (F w) := by
  unfold Dop
  rw [Finsupp.linearCombination_single, one_smul]

theorem Dlt_single (w : Word I) : Dlt R I (Finsupp.single w 1) = toF R (deconcat R w) := by
  unfold Dlt
  rw [Finsupp.linearCombination_single, one_smul]

def IsCoder' (deg : I → ℤ) (d : ℤ) (F : Word I → FreeMod R (Word I)) : Prop :=
  ∀ w, FreeMod.extend R (deconcat R) (F w) =
    FreeMod.extend R (fun p => FreeMod.add R (tensorLeft R F p)
      (tensorRight R (degWord deg) d F p)) (deconcat R w)

theorem IsCoder'_iff_CL (deg : I → ℤ) (d : ℤ) (F : Word I → FreeMod R (Word I)) :
    IsCoder' R I deg d F ↔ CL R deg d (fun w x => toF R (F w) x) := by
  have key : ∀ (w p q : Word I),
      toF R (FreeMod.extend R (fun p => FreeMod.add R (tensorLeft R F p)
        (tensorRight R (degWord deg) d F p)) (deconcat R w)) (p, q) =
      ((splits w.1).map (fun c => (if c.2 = q then toF R (F c.1) p else 0) +
        signR R (d * degWord deg c.1) * (if c.1 = p then toF R (F c.2) q else 0))).sum := by
    intro w p q
    rw [eval_rhs]
    congr 1
    apply List.map_congr_left
    intro c _
    rw [toF_add, Finsupp.add_apply, eval_tl, eval_tr]
  constructor
  · intro h w p q
    have := congrArg (fun t => toF R t (p, q)) (h w)
    rw [eval_lhs, key] at this
    exact this
  · intro h w
    apply toF_inj
    apply Finsupp.ext
    rintro ⟨p, q⟩
    rw [eval_lhs, key]
    exact h w p q

theorem toF_tensorLeft (F : Word I → FreeMod R (Word I)) (c : Word I × Word I) :
    toF R (tensorLeft R F c) = TLo R I (Dop R I F) (Finsupp.single c 1) := by
  rw [TLo_single, Dop_single]
  unfold tensorLeft
  rw [toF_extend]
  simp only [toF_basis]
  exact lc_single_eq_mapDomain (fun a' => (a', c.2)) _

theorem toF_tensorRight (deg : I → ℤ) (d : ℤ) (F : Word I → FreeMod R (Word I))
    (c : Word I × Word I) :
    toF R (tensorRight R (degWord deg) d F c) =
      TRo R I (sigO R I (fun a => signR R (d * degWord deg a))) (Dop R I F) (Finsupp.single c 1) := by
  rw [TRo_sigO_single, Dop_single]
  unfold tensorRight
  rw [toF_smul, toF_extend]
  simp only [toF_basis]
  rw [lc_single_eq_mapDomain (fun b' => (c.1, b')) _]

theorem IsCoder'_iff_op (deg : I → ℤ) (d : ℤ) (F : Word I → FreeMod R (Word I)) :
    IsCoder' R I deg d F ↔
      Dlt R I ∘ₗ Dop R I F =
        (TLo R I (Dop R I F) +
          TRo R I (sigO R I (fun a => signR R (d * degWord deg a))) (Dop R I F)) ∘ₗ Dlt R I := by
  have hL : ∀ w, toF R (FreeMod.extend R (deconcat R) (F w)) =
      (Dlt R I ∘ₗ Dop R I F) (Finsupp.single w 1) := by
    intro w
    rw [toF_extend, LinearMap.comp_apply, Dop_single]
    rfl
  have hR : ∀ w, toF R (FreeMod.extend R (fun p => FreeMod.add R (tensorLeft R F p)
      (tensorRight R (degWord deg) d F p)) (deconcat R w)) =
      ((TLo R I (Dop R I F) +
          TRo R I (sigO R I (fun a => signR R (d * degWord deg a))) (Dop R I F)) ∘ₗ Dlt R I)
        (Finsupp.single w 1) := by
    intro w
    rw [toF_extend, LinearMap.comp_apply, Dlt_single]
    have : (fun p => toF R (FreeMod.add R (tensorLeft R F p) (tensorRight R (degWord deg) d F p))) =
        fun p => (TLo R I (Dop R I F) +
          TRo R I (sigO R I (fun a => signR R (d * degWord deg a))) (Dop R I F))
            (Finsupp.single p 1) := by
      funext p
      rw [toF_add, toF_tensorLeft, toF_tensorRight]
      rfl
    rw [this, lc_single_self]
  constructor
  · intro h
    apply eq_of_basis
    intro w
    rw [← hL, ← hR, h w]
  · intro h w
    apply toF_inj
    rw [hL, hR, h]

theorem Dop_comp (F : Word I → FreeMod R (Word I)) :
    Dop R I (fun w => FreeMod.extend R F (F w)) = Dop R I F ∘ₗ Dop R I F := by
  apply eq_of_basis
  intro w
  rw [Dop_single, LinearMap.comp_apply, Dop_single, toF_extend]
  rfl

end Ops2

section Ops3

open scoped TensorProduct

theorem sq_algebra {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    (D σ : Module.End K V) (hσ : σ * σ = 1) (hodd : D * σ + σ * D = 0) :
    (TensorProduct.map D (1 : Module.End K V) + TensorProduct.map σ D) *
        (TensorProduct.map D (1 : Module.End K V) + TensorProduct.map σ D) =
      TensorProduct.map (D * D) (1 : Module.End K V) +
        TensorProduct.map (1 : Module.End K V) (D * D) := by
  have e1 : TensorProduct.map D (1 : Module.End K V) * TensorProduct.map D (1 : Module.End K V) =
      TensorProduct.map (D * D) (1 : Module.End K V) := by
    rw [← TensorProduct.map_mul, mul_one]
  have e2 : TensorProduct.map σ D * TensorProduct.map σ D =
      TensorProduct.map (1 : Module.End K V) (D * D) := by
    rw [← TensorProduct.map_mul, hσ]
  have e3 : TensorProduct.map D (1 : Module.End K V) * TensorProduct.map σ D +
      TensorProduct.map σ D * TensorProduct.map D (1 : Module.End K V) = 0 := by
    rw [← TensorProduct.map_mul, ← TensorProduct.map_mul, one_mul, mul_one,
      ← TensorProduct.map_add_left, hodd, TensorProduct.map_zero_left]
  calc _ = TensorProduct.map D (1 : Module.End K V) * TensorProduct.map D (1 : Module.End K V) +
        TensorProduct.map σ D * TensorProduct.map σ D +
        (TensorProduct.map D (1 : Module.End K V) * TensorProduct.map σ D +
      TensorProduct.map σ D * TensorProduct.map D (1 : Module.End K V)) := by
        simp only [add_mul, mul_add]; abel
    _ = _ := by rw [e3, add_zero, e1, e2]

variable (R : CommRingData.{u}) (I : Type u) [DecidableEq I]

theorem sigO_apply (s : Word I → R.Carrier) (v : VK R I) (y : Word I) :
    sigO R I s v y = s y * v y := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, Finsupp.add_apply, hf, hg, Finsupp.add_apply, mul_add]
  | single a r =>
    unfold sigO
    rw [Finsupp.linearCombination_single, Finsupp.smul_apply, Finsupp.smul_apply,
      Finsupp.single_apply, Finsupp.single_apply]
    by_cases h : a = y
    · subst h
      simp [mul_comm]
    · simp [h]

omit [DecidableEq I] in
theorem sigO_sq (s : Word I → R.Carrier) (hs : ∀ a, s a * s a = 1) :
    sigO R I s * sigO R I s = 1 := by
  apply eq_of_basis
  intro a
  have h : sigO R I s (Finsupp.single a 1) = s a • Finsupp.single a 1 := by
    unfold sigO
    rw [Finsupp.linearCombination_single, one_smul]
  rw [Module.End.mul_apply, h, map_smul, h, smul_smul, hs, one_smul]
  rfl

omit [DecidableEq I] in
theorem sigO_one (s : Word I → R.Carrier) (hs : ∀ a, s a = 1) : sigO R I s = 1 := by
  apply eq_of_basis
  intro a
  unfold sigO
  rw [Finsupp.linearCombination_single, one_smul, hs]
  simp

theorem IsCoder'_sq (deg : I → ℤ) (F : Word I → FreeMod R (Word I)) (h1 : IsCoder' R I deg 1 F)
    (hodd : ∀ a x, toF R (F a) x ≠ 0 →
      signR R (1 * degWord deg x) = - signR R (1 * degWord deg a)) :
    IsCoder' R I deg 2 (fun w => FreeMod.extend R F (F w)) := by
  rw [IsCoder'_iff_op] at h1 ⊢
  rw [Dop_comp]
  have hs2 : sigO R I (fun a => signR R (2 * degWord deg a)) = 1 := by
    apply sigO_one
    intro a
    simp [signR_eq, Int.mul_emod_right]
  have hs1 : sigO R I (fun a => signR R (1 * degWord deg a)) *
      sigO R I (fun a => signR R (1 * degWord deg a)) = 1 := by
    apply sigO_sq
    intro a
    exact signR_mul_self R _
  have hodd' : Dop R I F * sigO R I (fun a => signR R (1 * degWord deg a)) +
      sigO R I (fun a => signR R (1 * degWord deg a)) * Dop R I F = 0 := by
    apply eq_of_basis
    intro a
    apply Finsupp.ext
    intro y
    have h : sigO R I (fun a => signR R (1 * degWord deg a)) (Finsupp.single a 1) =
        signR R (1 * degWord deg a) • Finsupp.single a 1 := by
      unfold sigO
      rw [Finsupp.linearCombination_single, one_smul]
    rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, h, map_smul, Dop_single,
      Finsupp.add_apply, Finsupp.smul_apply, sigO_apply, LinearMap.zero_apply, Finsupp.zero_apply]
    by_cases hy : toF R (F a) y = 0
    · rw [hy]
      simp
    · rw [hodd a y hy]
      simp
  have hsq := sq_algebra (Dop R I F) (sigO R I (fun a => signR R (1 * degWord deg a))) hs1 hodd'
  have hcj : (TLo R I (Dop R I F) + TRo R I (sigO R I (fun a => signR R (1 * degWord deg a)))
        (Dop R I F)) * (TLo R I (Dop R I F) +
        TRo R I (sigO R I (fun a => signR R (1 * degWord deg a))) (Dop R I F)) =
      cj R I ((TensorProduct.map (Dop R I F) (1 : Module.End R.Carrier (VK R I)) +
          TensorProduct.map (sigO R I (fun a => signR R (1 * degWord deg a))) (Dop R I F)) *
        (TensorProduct.map (Dop R I F) (1 : Module.End R.Carrier (VK R I)) +
          TensorProduct.map (sigO R I (fun a => signR R (1 * degWord deg a))) (Dop R I F))) := by
    show (cj R I (TensorProduct.map (Dop R I F) (1 : Module.End R.Carrier (VK R I))) +
        cj R I (TensorProduct.map (sigO R I (fun a => signR R (1 * degWord deg a))) (Dop R I F))) *
      (cj R I (TensorProduct.map (Dop R I F) (1 : Module.End R.Carrier (VK R I))) +
        cj R I (TensorProduct.map (sigO R I (fun a => signR R (1 * degWord deg a))) (Dop R I F))) = _
    rw [← cj_add, cj_mul]
  have hcj' : (TLo R I (Dop R I F) + TRo R I (sigO R I (fun a => signR R (1 * degWord deg a)))
        (Dop R I F)) * (TLo R I (Dop R I F) +
        TRo R I (sigO R I (fun a => signR R (1 * degWord deg a))) (Dop R I F)) =
      TLo R I (Dop R I F ∘ₗ Dop R I F) +
        TRo R I (1 : Module.End R.Carrier (VK R I)) (Dop R I F ∘ₗ Dop R I F) := by
    rw [hcj, hsq, cj_add]
    rfl
  rw [hs2]
  have h2 : Dlt R I ∘ₗ (Dop R I F ∘ₗ Dop R I F) =
      (Dlt R I ∘ₗ Dop R I F) ∘ₗ Dop R I F := rfl
  rw [h2, h1]
  have h3 : ((TLo R I (Dop R I F) + TRo R I (sigO R I (fun a => signR R (1 * degWord deg a)))
        (Dop R I F)) ∘ₗ Dlt R I) ∘ₗ Dop R I F =
      (TLo R I (Dop R I F) + TRo R I (sigO R I (fun a => signR R (1 * degWord deg a)))
        (Dop R I F)) ∘ₗ (Dlt R I ∘ₗ Dop R I F) := rfl
  rw [h3, h1]
  have h4 : ∀ X Y : Module.End R.Carrier (VVK R I), (X ∘ₗ (Y ∘ₗ Dlt R I)) = (X * Y) ∘ₗ Dlt R I :=
    fun _ _ => rfl
  rw [h4, hcj']

end Ops3

section Part3a

variable (R : CommRingData.{u}) {I : Type u} [DecidableEq I] (deg : I → ℤ)

omit [DecidableEq I] in
theorem degList_sDeg (l : List I) : degList (sDeg deg) l = degList deg l - l.length := by
  induction l with
  | nil => simp [degList]
  | cons x rest ih =>
    simp only [degList, sDeg, ih, List.length_cons]
    push_cast
    ring

omit [DecidableEq I] in
theorem dec_append (a b : List I) :
    decalageExp deg (a ++ b) =
      decalageExp deg a + (b.length : ℤ) * degList deg a + decalageExp deg b := by
  induction a with
  | nil => simp [decalageExp, degList]
  | cons x rest ih =>
    simp only [List.cons_append, decalageExp, ih, degList, List.length_append]
    push_cast
    ring

theorem signR_one : signR R 1 = -1 := by
  simp [signR_eq]

theorem FreeMod_smul_smul_sign (k : ℤ) (x : FreeMod R I) :
    FreeMod.smul R (signR R k) (FreeMod.smul R (signR R k) x) = x := by
  apply toF_inj
  rw [toF_smul, toF_smul, smul_smul, signR_mul_self, one_smul]

def bOf (m : Word I → FreeMod R I)
    (hm : ∀ w y, FreeMod.coeff R (m w) y ≠ R.zero →
      deg y = degWord deg w + (2 - (w.1.length : ℤ))) :
    MultilinearFamily R I (sDeg deg) 1 :=
  ⟨fun w => FreeMod.smul R (signR R (decalageExp deg w.1)) (m w), fun w y h => by
    rw [FreeMod.coeff_smul_def] at h
    have h' : FreeMod.coeff R (m w) y ≠ R.zero := fun h0 => h (by rw [h0]; exact ring_mul_zero R _)
    have h2 := hm w y h'
    have e : degWord (sDeg deg) w = degWord deg w - (w.1.length : ℤ) := degList_sDeg deg w.1
    show deg y - 1 = degWord (sDeg deg) w + 1
    rw [e]
    omega⟩

def mOf (b : MultilinearFamily R I (sDeg deg) 1) (w : Word I) : FreeMod R I :=
  FreeMod.smul R (signR R (decalageExp deg w.1)) (b.map w)

theorem mOf_isDeg (b : MultilinearFamily R I (sDeg deg) 1) (w : Word I) (y : I)
    (h : FreeMod.coeff R (mOf R deg b w) y ≠ R.zero) :
    deg y = degWord deg w + (2 - (w.1.length : ℤ)) := by
  unfold mOf at h
  rw [FreeMod.coeff_smul_def] at h
  have h' : FreeMod.coeff R (b.map w) y ≠ R.zero := fun h0 => h (by rw [h0]; exact ring_mul_zero R _)
  have h2 := b.isDeg w y h'
  have e : degWord (sDeg deg) w = degWord deg w - (w.1.length : ℤ) := degList_sDeg deg w.1
  have h3 : deg y - 1 = degWord (sDeg deg) w + 1 := h2
  rw [e] at h3
  omega

theorem mOf_bOf (m : Word I → FreeMod R I)
    (hm : ∀ w y, FreeMod.coeff R (m w) y ≠ R.zero →
      deg y = degWord deg w + (2 - (w.1.length : ℤ))) (w : Word I) :
    mOf R deg (bOf R deg m hm) w = m w :=
  FreeMod_smul_smul_sign R _ _

theorem bOf_mOf (b : MultilinearFamily R I (sDeg deg) 1)
    (hm : ∀ w y, FreeMod.coeff R (mOf R deg b w) y ≠ R.zero →
      deg y = degWord deg w + (2 - (w.1.length : ℤ))) :
    bOf R deg (mOf R deg b) hm = b := by
  obtain ⟨map, hdeg⟩ := b
  have : (fun w => FreeMod.smul R (signR R (decalageExp deg w.1)) (mOf R deg ⟨map, hdeg⟩ w)) = map := by
    funext w
    exact FreeMod_smul_smul_sign R _ _
  show (⟨fun w => FreeMod.smul R (signR R (decalageExp deg w.1))
    (mOf R deg ⟨map, hdeg⟩ w), _⟩ : MultilinearFamily R I (sDeg deg) 1) = ⟨map, hdeg⟩
  congr

theorem Dfun_odd (b : MultilinearFamily R I (sDeg deg) 1) (a x : Word I)
    (h : toF R (Dfun R (sDeg deg) 1 b a) x ≠ 0) :
    signR R (1 * degWord (sDeg deg) x) = - signR R (1 * degWord (sDeg deg) a) := by
  have h' : FreeMod.coeff R (Dfun R (sDeg deg) 1 b a) x ≠ R.zero := by
    rw [← toF_apply]
    exact h
  have h2 := Dfun_isDeg R (sDeg deg) 1 b a x h'
  rw [h2, show (1 : ℤ) * (degWord (sDeg deg) a + 1) = 1 * degWord (sDeg deg) a + 1 by ring,
    signR_add, signR_one, mul_neg_one]

end Part3a

section Part3b

variable (R : CommRingData.{u}) {I : Type u} [DecidableEq I] (deg : I → ℤ) (d : ℤ)

omit [DecidableEq I] in
theorem lc_eval_congr {α β β' : Type*} (g1 : α → β →₀ R.Carrier) (g2 : α → β' →₀ R.Carrier)
    (x1 : β) (x2 : β')
    (h : ∀ a, g1 a x1 = g2 a x2) (v : α →₀ R.Carrier) :
    Finsupp.linearCombination R.Carrier g1 v x1 = Finsupp.linearCombination R.Carrier g2 v x2 := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum_apply,
    Finsupp.sum_apply]
  apply Finsupp.sum_congr
  intro a _
  simp only [Finsupp.smul_apply, h a]

theorem PI (b : MultilinearFamily R I deg d) (w : Word I) :
    projF R (FreeMod.extend R (Dfun R deg d b) (Dfun R deg d b w)) =
      FreeMod.sumList R ((triples w.1).map (fun tr =>
        FreeMod.smul R (signR R (d * degList deg tr.1))
          (FreeMod.extend R (fun y => b.map (insF tr.1 tr.2.2 y)) (b.map tr.2.1)))) := by
  apply toF_inj
  apply Finsupp.ext
  intro y
  rw [toF_projF, toF_extend, toF_Dfun, toF_sumList, map_list_sum, lsum_apply, lsum_apply]
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro tr _
  simp only [Function.comp_apply]
  rw [toF_termD, map_smul, Finsupp.linearCombination_mapDomain, toF_smul, toF_extend,
    Finsupp.smul_apply, Finsupp.smul_apply]
  congr 1
  show Finsupp.linearCombination R.Carrier ((fun a => toF R (Dfun R deg d b a)) ∘ insF tr.1 tr.2.2)
    (toF R (b.map tr.2.1)) (oneW y) = _
  refine lc_eval_congr R ((fun a => toF R (Dfun R deg d b a)) ∘ insF tr.1 tr.2.2)
    (fun a => toF R (b.map (insF tr.1 tr.2.2 a))) (oneW y) y (fun a => ?_) (toF R (b.map tr.2.1))
  show toF R (Dfun R deg d b (insF tr.1 tr.2.2 a)) (oneW y) = _
  have := Am_proj R deg d b (insF tr.1 tr.2.2 a) y
  unfold Am at this
  rw [this]
  rfl

omit [DecidableEq I] in
theorem sign_lemma (u z : List I) (v w : Word I) (y : I) (hw : u ++ v.1 ++ z = w.1)
    (hdy : deg y = degList deg v.1 + (2 - (v.1.length : ℤ))) :
    signR R ((u.length : ℤ) + (v.1.length : ℤ) * (z.length : ℤ) +
        (2 - (v.1.length : ℤ)) * degList deg u) =
      signR R (decalageExp deg w.1) * signR R (1 * degList (sDeg deg) u) *
        signR R (decalageExp deg v.1) * signR R (decalageExp deg (u ++ [y] ++ z)) := by
  simp only [← signR_add]
  apply signR_congr
  rw [← hw]
  simp only [dec_append, degList_sDeg, degList_append, decalageExp, degList,
    List.length_singleton, List.length_nil, hdy]
  apply Int.emod_eq_zero_of_dvd
  refine ⟨(u.length : ℤ) + (v.1.length : ℤ) * (z.length : ℤ) - (v.1.length : ℤ) * degList deg u -
    (z.length : ℤ) * degList deg u - decalageExp deg u - decalageExp deg v.1 - decalageExp deg z -
    (z.length : ℤ) * degList deg v.1 - (z.length : ℤ), ?_⟩
  push_cast
  ring

end Part3b

section Part3c

variable (R : CommRingData.{u}) {I : Type u} [DecidableEq I] (deg : I → ℤ)

def termS (m : Word I → FreeMod R I) (tr : List I × Word I × List I) : FreeMod R I :=
  FreeMod.smul R (signR R ((tr.1.length : ℤ) + (tr.2.1.1.length : ℤ) * (tr.2.2.length : ℤ) +
      (2 - (tr.2.1.1.length : ℤ)) * degList deg tr.1))
    (FreeMod.extend R (fun y => m (insF tr.1 tr.2.2 y)) (m tr.2.1))

def SS (m : Word I → FreeMod R I) (w : Word I) : FreeMod R I :=
  FreeMod.sumList R ((triples w.1).map (termS R deg m))

theorem bOf_map (m : Word I → FreeMod R I)
    (hm : ∀ w y, FreeMod.coeff R (m w) y ≠ R.zero →
      deg y = degWord deg w + (2 - (w.1.length : ℤ))) (x : Word I) :
    (bOf R deg m hm).map x = FreeMod.smul R (signR R (decalageExp deg x.1)) (m x) := rfl

theorem termS_eq (m : Word I → FreeMod R I)
    (hm : ∀ w y, FreeMod.coeff R (m w) y ≠ R.zero →
      deg y = degWord deg w + (2 - (w.1.length : ℤ)))
    (w : Word I) (tr : List I × Word I × List I) (htr : tr ∈ triples w.1) :
    termS R deg m tr = FreeMod.smul R (signR R (decalageExp deg w.1))
      (FreeMod.smul R (signR R (1 * degList (sDeg deg) tr.1))
        (FreeMod.extend R (fun y => (bOf R deg m hm).map (insF tr.1 tr.2.2 y))
          ((bOf R deg m hm).map tr.2.1))) := by
  have hw := mem_triples w.1 tr htr
  apply toF_inj
  unfold termS
  simp only [toF_smul, toF_extend, bOf_map, map_smul]
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  simp only [Finsupp.smul_sum, smul_smul]
  apply Finsupp.sum_congr
  intro y hy
  have hy' : toF R (m tr.2.1) y ≠ 0 := Finsupp.mem_support_iff.mp hy
  rw [toF_apply] at hy'
  have hdy := hm tr.2.1 y hy'
  have hs := sign_lemma R deg tr.1 tr.2.2 tr.2.1 w y hw hdy
  have e : (insF tr.1 tr.2.2 y).1 = tr.1 ++ [y] ++ tr.2.2 := rfl
  rw [e, hs]
  congr 1
  ring

theorem SS_eq (m : Word I → FreeMod R I)
    (hm : ∀ w y, FreeMod.coeff R (m w) y ≠ R.zero →
      deg y = degWord deg w + (2 - (w.1.length : ℤ))) (w : Word I) :
    SS R deg m w = FreeMod.smul R (signR R (decalageExp deg w.1))
      (projF R (FreeMod.extend R (Dfun R (sDeg deg) 1 (bOf R deg m hm))
        (Dfun R (sDeg deg) 1 (bOf R deg m hm) w))) := by
  rw [PI]
  apply toF_inj
  unfold SS
  rw [toF_sumList, toF_smul, toF_sumList, List.smul_sum, List.map_map, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro tr htr
  simp only [Function.comp_apply]
  rw [termS_eq R deg m hm w tr htr, toF_smul]

end Part3c

section Part3d

variable (R : CommRingData.{u}) {I : Type u} [DecidableEq I] (deg : I → ℤ)

theorem projF_zero : projF R (FreeMod.zero R : FreeMod R (Word I)) = FreeMod.zero R := by
  apply toF_inj
  apply Finsupp.ext
  intro y
  rw [toF_projF, toF_zero, toF_zero]
  rfl

theorem FreeMod_smul_zero (r : R.Carrier) : FreeMod.smul R r (FreeMod.zero R : FreeMod R I) =
    FreeMod.zero R := by
  apply toF_inj
  rw [toF_smul, toF_zero, smul_zero]

theorem sq_of_SS (m : Word I → FreeMod R I)
    (hm : ∀ w y, FreeMod.coeff R (m w) y ≠ R.zero →
      deg y = degWord deg w + (2 - (w.1.length : ℤ)))
    (h : ∀ w, SS R deg m w = FreeMod.zero R) (w : Word I) :
    FreeMod.extend R (Dfun R (sDeg deg) 1 (bOf R deg m hm))
      (Dfun R (sDeg deg) 1 (bOf R deg m hm) w) = FreeMod.zero R := by
  have hproj : ∀ w, projF R (FreeMod.extend R (Dfun R (sDeg deg) 1 (bOf R deg m hm))
      (Dfun R (sDeg deg) 1 (bOf R deg m hm) w)) = FreeMod.zero R := by
    intro w
    have h1 := SS_eq R deg m hm w
    rw [h w] at h1
    calc _ = FreeMod.smul R (signR R (decalageExp deg w.1)) (FreeMod.smul R (signR R (decalageExp deg w.1))
          (projF R (FreeMod.extend R (Dfun R (sDeg deg) 1 (bOf R deg m hm))
            (Dfun R (sDeg deg) 1 (bOf R deg m hm) w)))) := (FreeMod_smul_smul_sign R _ _).symm
      _ = FreeMod.smul R (signR R (decalageExp deg w.1)) (FreeMod.zero R) := by rw [← h1]
      _ = FreeMod.zero R := FreeMod_smul_zero R _
  have hCoder : IsCoder' R I (sDeg deg) 1 (Dfun R (sDeg deg) 1 (bOf R deg m hm)) :=
    (CoderivOfMF R (sDeg deg) 1 (bOf R deg m hm)).isCoder
  have hG : IsCoder' R I (sDeg deg) 2
      (fun w => FreeMod.extend R (Dfun R (sDeg deg) 1 (bOf R deg m hm))
        (Dfun R (sDeg deg) 1 (bOf R deg m hm) w)) :=
    IsCoder'_sq R I (sDeg deg) _ hCoder (Dfun_odd R deg (bOf R deg m hm))
  have hCL := (IsCoder'_iff_CL R I (sDeg deg) 2 _).mp hG
  have hz := CL_unique R (sDeg deg) 2 _ hCL (fun w y => by
    show toF R (FreeMod.extend R (Dfun R (sDeg deg) 1 (bOf R deg m hm))
      (Dfun R (sDeg deg) 1 (bOf R deg m hm) w)) (oneW y) = 0
    rw [← toF_projF, hproj w, toF_zero]
    rfl)
  apply toF_inj
  apply Finsupp.ext
  intro x
  rw [toF_zero]
  exact hz w x

end Part3d

section Part3e

variable (R : CommRingData.{u}) {I : Type u} [DecidableEq I] (deg : I → ℤ)

noncomputable def toSQ (A : AInfStruct R I deg) : SquareZeroCoderiv R I deg :=
  ⟨CoderivOfMF R (sDeg deg) 1 (bOf R deg A.m A.isDeg),
    fun w => sq_of_SS R deg A.m A.isDeg (fun w => A.stasheff w) w⟩

noncomputable def ofSQ (D : SquareZeroCoderiv R I deg) : AInfStruct R I deg :=
  ⟨mOf R deg (MFofCoderiv R (sDeg deg) 1 D.coder),
    mOf_isDeg R deg (MFofCoderiv R (sDeg deg) 1 D.coder),
    fun w => by
      have hm := mOf_isDeg R deg (MFofCoderiv R (sDeg deg) 1 D.coder)
      have key : SS R deg (mOf R deg (MFofCoderiv R (sDeg deg) 1 D.coder)) w = FreeMod.zero R := by
        rw [SS_eq R deg _ hm w, bOf_mOf R deg _ hm]
        have hfn : Dfun R (sDeg deg) 1 (MFofCoderiv R (sDeg deg) 1 D.coder) = D.coder.endo.fn :=
          congrArg (fun C => C.endo.fn) (CoderivOfMF_MFofCoderiv R (sDeg deg) 1 D.coder)
        rw [hfn]
        have hz : FreeMod.extend R D.coder.endo.fn (D.coder.endo.fn w) = FreeMod.zero R := D.sq_zero w
        rw [hz, projF_zero]
        exact FreeMod_smul_zero R _
      exact key⟩

theorem toSQ_proj (A : AInfStruct R I deg) (w : Word I) (y : I) :
    FreeMod.coeff R ((toSQ R deg A).coder.endo.fn w) ⟨[y], List.cons_ne_nil _ _⟩ =
      R.mul (signR R (decalageExp deg w.1)) (FreeMod.coeff R (A.m w) y) := by
  rw [← toF_apply]
  show toF R (Dfun R (sDeg deg) 1 (bOf R deg A.m A.isDeg) w) (oneW y) = _
  have := Am_proj R (sDeg deg) 1 (bOf R deg A.m A.isDeg) w y
  unfold Am at this
  rw [this]
  show toF R (FreeMod.smul R (signR R (decalageExp deg w.1)) (A.m w)) y = _
  rw [toF_smul, Finsupp.smul_apply, smul_eq_mul, toF_apply]
  rfl

theorem part3 : ∃ e : AInfStruct R I deg ≃ SquareZeroCoderiv R I deg,
    ∀ (A : AInfStruct R I deg) (w : Word I) (y : I),
      FreeMod.coeff R ((e A).coder.endo.fn w) ⟨[y], List.cons_ne_nil _ _⟩ =
        R.mul (signR R (decalageExp deg w.1)) (FreeMod.coeff R (A.m w) y) := by
  refine ⟨⟨toSQ R deg, ofSQ R deg, ?_, ?_⟩, ?_⟩
  · intro A
    obtain ⟨m, hdeg, hst⟩ := A
    have hm : mOf R deg (MFofCoderiv R (sDeg deg) 1
        (CoderivOfMF R (sDeg deg) 1 (bOf R deg m hdeg))) = m := by
      funext w
      rw [MFofCoderiv_CoderivOfMF]
      exact mOf_bOf R deg m hdeg w
    show (⟨mOf R deg (MFofCoderiv R (sDeg deg) 1
        (CoderivOfMF R (sDeg deg) 1 (bOf R deg m hdeg))), _, _⟩ : AInfStruct R I deg) =
      ⟨m, hdeg, hst⟩
    congr
  · intro D
    obtain ⟨coder, sq⟩ := D
    show (⟨CoderivOfMF R (sDeg deg) 1 (bOf R deg (mOf R deg (MFofCoderiv R (sDeg deg) 1 coder)) _), _⟩ :
      SquareZeroCoderiv R I deg) = ⟨coder, sq⟩
    have hc : CoderivOfMF R (sDeg deg) 1 (bOf R deg (mOf R deg (MFofCoderiv R (sDeg deg) 1 coder))
        (mOf_isDeg R deg (MFofCoderiv R (sDeg deg) 1 coder))) = coder := by
      rw [bOf_mOf R deg _ (mOf_isDeg R deg (MFofCoderiv R (sDeg deg) 1 coder))]
      exact CoderivOfMF_MFofCoderiv R (sDeg deg) 1 coder
    congr
  · intro A w y
    exact toSQ_proj R deg A w y

end Part3e

section Examples

variable (R : CommRingData.{u}) {I : Type u} [DecidableEq I]

theorem sumList_zero_of (L : List (FreeMod R I)) (h : ∀ x ∈ L, x = FreeMod.zero R) :
    FreeMod.sumList R L = FreeMod.zero R := by
  apply toF_inj
  rw [toF_sumList, toF_zero]
  apply List.sum_eq_zero
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  rw [h y hy, toF_zero]

theorem coeff_basis' (b y : I) :
    FreeMod.coeff R (FreeMod.basis R b) y = if b = y then (1 : R.Carrier) else 0 := by
  rw [← toF_apply, toF_basis, Finsupp.single_apply]

theorem SS_zero_of_disjoint (deg : I → ℤ) (m : Word I → FreeMod R I)
    (hout : ∀ v y, FreeMod.coeff R (m v) y ≠ R.zero →
      ∀ u z : List I, m (insF u z y) = FreeMod.zero R) (w : Word I) :
    SS R deg m w = FreeMod.zero R := by
  apply sumList_zero_of
  intro x hx
  rw [List.mem_map] at hx
  obtain ⟨tr, _, rfl⟩ := hx
  unfold termS
  apply toF_inj
  rw [toF_smul, toF_extend, toF_zero]
  have : Finsupp.linearCombination R.Carrier (fun y => toF R (m (insF tr.1 tr.2.2 y)))
      (toF R (m tr.2.1)) = 0 := by
    rw [Finsupp.linearCombination_apply]
    apply Finset.sum_eq_zero
    intro y hy
    have hy' : toF R (m tr.2.1) y ≠ 0 := Finsupp.mem_support_iff.mp hy
    rw [toF_apply] at hy'
    show (toF R (m tr.2.1)) y • toF R (m (insF tr.1 tr.2.2 y)) = 0
    rw [hout tr.2.1 y hy' tr.1 tr.2.2, toF_zero, smul_zero]
  rw [this, smul_zero]

end Examples

section Part4

def deg4 (i : Fin 4) : ℤ := if i = 1 then 1 else 0

def m4 (w : Word (Fin 4)) : FreeMod ZRing (Fin 4) :=
  if w.1 = [0] then FreeMod.basis ZRing 1
  else if w.1 = [2, 2] then FreeMod.basis ZRing 3 else FreeMod.zero ZRing

theorem ZRing_one_ne : (1 : ZRing.Carrier) ≠ 0 := by
  show (1 : ℤ) ≠ 0
  norm_num

theorem m4_deg : ∀ (w : Word (Fin 4)) (y : Fin 4), FreeMod.coeff ZRing (m4 w) y ≠ ZRing.zero →
    deg4 y = degWord deg4 w + (2 - (w.1.length : ℤ)) := by
  intro w y h
  unfold m4 at h
  by_cases h1 : w.1 = [0]
  · rw [if_pos h1, coeff_basis'] at h
    by_cases hy : (1 : Fin 4) = y
    · subst hy
      show deg4 1 = degList deg4 w.1 + _
      rw [h1]
      simp [degList, deg4]
    · rw [if_neg hy] at h
      exact absurd rfl h
  · by_cases h2 : w.1 = [2, 2]
    · rw [if_neg h1, if_pos h2, coeff_basis'] at h
      by_cases hy : (3 : Fin 4) = y
      · subst hy
        show deg4 3 = degList deg4 w.1 + _
        rw [h2]
        simp [degList, deg4]
      · rw [if_neg hy] at h
        exact absurd rfl h
    · rw [if_neg h1, if_neg h2] at h
      exact absurd rfl h

theorem m4_out : ∀ (v : Word (Fin 4)) (y : Fin 4), FreeMod.coeff ZRing (m4 v) y ≠ ZRing.zero →
    ∀ u z : List (Fin 4), m4 (insF u z y) = FreeMod.zero ZRing := by
  intro v y h u z
  have hy : y = 1 ∨ y = 3 := by
    unfold m4 at h
    by_cases h1 : v.1 = [0]
    · rw [if_pos h1, coeff_basis'] at h
      by_cases hy : (1 : Fin 4) = y
      · exact Or.inl hy.symm
      · rw [if_neg hy] at h
        exact absurd rfl h
    · by_cases h2 : v.1 = [2, 2]
      · rw [if_neg h1, if_pos h2, coeff_basis'] at h
        by_cases hy : (3 : Fin 4) = y
        · exact Or.inr hy.symm
        · rw [if_neg hy] at h
          exact absurd rfl h
      · rw [if_neg h1, if_neg h2] at h
        exact absurd rfl h
  unfold m4
  have e : (insF u z y).1 = u ++ [y] ++ z := rfl
  have h1 : ¬ (insF u z y).1 = [0] := by
    intro hh
    rw [e] at hh
    have : y ∈ ([0] : List (Fin 4)) := by rw [← hh]; simp
    rcases hy with rfl | rfl <;> simp at this
  have h2 : ¬ (insF u z y).1 = [2, 2] := by
    intro hh
    rw [e] at hh
    have : y ∈ ([2, 2] : List (Fin 4)) := by rw [← hh]; simp
    rcases hy with rfl | rfl <;> simp at this
  rw [if_neg h1, if_neg h2]

def A4 : AInfStruct ZRing (Fin 4) deg4 :=
  ⟨m4, m4_deg, fun w => SS_zero_of_disjoint ZRing deg4 m4 m4_out w⟩

theorem part4 : ∃ (I : Type) (_ : DecidableEq I) (deg : I → Int) (A : AInfStruct ZRing I deg),
      (∃ x y, FreeMod.coeff ZRing (A.m ⟨[x], List.cons_ne_nil _ _⟩) y ≠ ZRing.zero) ∧
      (∃ x₁ x₂ y, FreeMod.coeff ZRing (A.m ⟨[x₁, x₂], List.cons_ne_nil _ _⟩) y ≠ ZRing.zero) ∧
      (∀ w, w.1.length ≥ 3 → A.m w = FreeMod.zero ZRing) := by
  refine ⟨Fin 4, inferInstance, deg4, A4, ⟨0, 1, ?_⟩, ⟨2, 2, 3, ?_⟩, ?_⟩
  · show FreeMod.coeff ZRing (m4 ⟨[0], List.cons_ne_nil _ _⟩) 1 ≠ ZRing.zero
    unfold m4
    rw [if_pos rfl, coeff_basis', if_pos rfl]
    exact ZRing_one_ne
  · show FreeMod.coeff ZRing (m4 ⟨[2, 2], List.cons_ne_nil _ _⟩) 3 ≠ ZRing.zero
    unfold m4
    rw [if_neg (by decide), if_pos rfl, coeff_basis', if_pos rfl]
    exact ZRing_one_ne
  · intro w hw
    show m4 w = _
    unfold m4
    have h1 : ¬ w.1 = [0] := by
      intro h
      rw [h] at hw
      simp at hw
    have h2 : ¬ w.1 = [2, 2] := by
      intro h
      rw [h] at hw
      simp at hw
    rw [if_neg h1, if_neg h2]

end Part4

section Part5

def deg5 (i : Fin 2) : ℤ := if i = 0 then 0 else -1

def m5 (w : Word (Fin 2)) : FreeMod ZRing (Fin 2) :=
  if w.1 = [0, 0, 0] then FreeMod.basis ZRing 1 else FreeMod.zero ZRing

theorem m5_deg : ∀ (w : Word (Fin 2)) (y : Fin 2), FreeMod.coeff ZRing (m5 w) y ≠ ZRing.zero →
    deg5 y = degWord deg5 w + (2 - (w.1.length : ℤ)) := by
  intro w y h
  unfold m5 at h
  by_cases h1 : w.1 = [0, 0, 0]
  · rw [if_pos h1, coeff_basis'] at h
    by_cases hy : (1 : Fin 2) = y
    · subst hy
      show deg5 1 = degList deg5 w.1 + _
      rw [h1]
      simp [degList, deg5]
    · rw [if_neg hy] at h
      exact absurd rfl h
  · rw [if_neg h1] at h
    exact absurd rfl h

theorem m5_out : ∀ (v : Word (Fin 2)) (y : Fin 2), FreeMod.coeff ZRing (m5 v) y ≠ ZRing.zero →
    ∀ u z : List (Fin 2), m5 (insF u z y) = FreeMod.zero ZRing := by
  intro v y h u z
  have hy : y = 1 := by
    unfold m5 at h
    by_cases h1 : v.1 = [0, 0, 0]
    · rw [if_pos h1, coeff_basis'] at h
      by_cases hy : (1 : Fin 2) = y
      · exact hy.symm
      · rw [if_neg hy] at h
        exact absurd rfl h
    · rw [if_neg h1] at h
      exact absurd rfl h
  unfold m5
  have e : (insF u z y).1 = u ++ [y] ++ z := rfl
  have h1 : ¬ (insF u z y).1 = [0, 0, 0] := by
    intro hh
    rw [e] at hh
    have : y ∈ ([0, 0, 0] : List (Fin 2)) := by rw [← hh]; simp
    subst hy
    simp at this
  rw [if_neg h1]

def A5 : AInfStruct ZRing (Fin 2) deg5 :=
  ⟨m5, m5_deg, fun w => SS_zero_of_disjoint ZRing deg5 m5 m5_out w⟩

theorem part5 : ∃ (I : Type) (_ : DecidableEq I) (deg : I → Int)
        (A : AInfStruct ZRing I deg) (D : SquareZeroCoderiv ZRing I deg),
      (∃ x₁ x₂ x₃ y, FreeMod.coeff ZRing (A.m ⟨[x₁, x₂, x₃], List.cons_ne_nil _ _⟩) y ≠ ZRing.zero) ∧
      (∀ w y, FreeMod.coeff ZRing (D.coder.endo.fn w) ⟨[y], List.cons_ne_nil _ _⟩ =
        ZRing.mul (signR ZRing (decalageExp deg w.1)) (FreeMod.coeff ZRing (A.m w) y)) ∧
      (∃ w u, w.1.length = 4 ∧ u.1.length = 2 ∧ FreeMod.coeff ZRing (D.coder.endo.fn w) u ≠ ZRing.zero) := by
  refine ⟨Fin 2, inferInstance, deg5, A5, toSQ ZRing deg5 A5, ⟨0, 0, 0, 1, ?_⟩,
    fun w y => toSQ_proj ZRing deg5 A5 w y,
    ⟨⟨[0, 0, 0, 0], List.cons_ne_nil _ _⟩, ⟨[0, 1], List.cons_ne_nil _ _⟩, rfl, rfl, ?_⟩⟩
  · show FreeMod.coeff ZRing (m5 ⟨[0, 0, 0], List.cons_ne_nil _ _⟩) 1 ≠ ZRing.zero
    unfold m5
    rw [if_pos rfl, coeff_basis', if_pos rfl]
    exact ZRing_one_ne
  · rw [← toF_apply]
    have := Am_CL ZRing (sDeg deg5) 1 (bOf ZRing deg5 m5 m5_deg)
      ⟨[0, 0, 0, 0], List.cons_ne_nil _ _⟩ (oneW 0) (oneW 1)
    unfold Am at this
    show toF ZRing (Dfun ZRing (sDeg deg5) 1 (bOf ZRing deg5 m5 m5_deg) _) (catW (oneW 0) (oneW 1)) ≠ 0
    rw [this]
    simp [splits, oneW]
    have hb : toF ZRing (Dfun ZRing (sDeg deg5) 1 (bOf ZRing deg5 m5 m5_deg)
        ⟨[0, 0, 0], List.cons_ne_nil _ _⟩) ⟨[1], List.cons_ne_nil _ _⟩ = 1 := by
      have h1 := Am_proj ZRing (sDeg deg5) 1 (bOf ZRing deg5 m5 m5_deg)
        ⟨[0, 0, 0], List.cons_ne_nil _ _⟩ 1
      unfold Am at h1
      show toF ZRing (Dfun ZRing (sDeg deg5) 1 (bOf ZRing deg5 m5 m5_deg)
        ⟨[0, 0, 0], List.cons_ne_nil _ _⟩) (oneW 1) = 1
      rw [h1]
      show toF ZRing (FreeMod.smul ZRing (signR ZRing (decalageExp deg5 [0, 0, 0]))
        (m5 ⟨[0, 0, 0], List.cons_ne_nil _ _⟩)) 1 = 1
      rw [toF_smul, Finsupp.smul_apply, smul_eq_mul, toF_apply]
      have h2 : decalageExp deg5 [0, 0, 0] = 0 := by simp [decalageExp, deg5]
      rw [h2, signR_zero]
      unfold m5
      rw [if_pos rfl, coeff_basis', if_pos rfl, one_mul]
    have hs : signR ZRing (degWord (sDeg deg5) ⟨[0], List.cons_ne_nil _ _⟩) = -1 := by
      have h3 : degWord (sDeg deg5) (⟨[0], List.cons_ne_nil _ _⟩ : Word (Fin 2)) = -1 := by
        simp [degWord, degList, sDeg, deg5]
      rw [h3]
      simp [signR_eq]
    rw [hb, hs, mul_one, neg_eq_zero]
    exact ZRing_one_ne

end Part5

end OMA.A256117
theorem OMA.solution : type_of% @OMA.S_mo_256117.main := by
  refine ⟨fun R I _ => OMA.A256117.part1 R, fun R I _ deg d => OMA.A256117.part2 R deg d,
    fun R I _ deg => OMA.A256117.part3 R deg, OMA.A256117.part4, OMA.A256117.part5⟩
