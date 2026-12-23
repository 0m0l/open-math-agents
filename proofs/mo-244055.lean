import OMAStatements.S_mo_244055
import Mathlib

open scoped BigOperators
open Filter Topology Finset

namespace Mo244055Proof

open OMA.S_mo_244055

/-! ## Piece 1: Exact algebraic identity for `schurValue` -/

/-- Complete homogeneous symmetric polynomial evaluated at `z` restricted to indices in `S`. -/
noncomputable def evalH {n : ℕ} (z : Fin n → ℂ) (S : Finset (Fin n)) (k : ℕ) : ℂ :=
  ∑ s : Sym {j : Fin n // j ∈ S} k, (s.1.map (fun j => z j.1)).prod

/-- Integer-indexed version of `evalH`, vanishing at negative indices. -/
noncomputable def evalHZ {n : ℕ} (z : Fin n → ℂ) (S : Finset (Fin n)) (k : ℤ) : ℂ :=
  if k < 0 then 0 else evalH z S k.toNat

/-- Elementary symmetric polynomial evaluated at `z` restricted to indices in `S`. -/
noncomputable def evalE {n : ℕ} (z : Fin n → ℂ) (S : Finset (Fin n)) (k : ℕ) : ℂ :=
  ∑ s ∈ S.powersetCard k, ∏ j ∈ s, z j

private lemma evalH_univ {n : ℕ} (z : Fin n → ℂ) (k : ℕ) :
    evalH z Finset.univ k = MvPolynomial.eval z (MvPolynomial.hsymm (Fin n) ℂ k) := by
  classical
  unfold evalH MvPolynomial.hsymm
  rw [map_sum]
  let e : {j : Fin n // j ∈ (Finset.univ : Finset (Fin n))} ≃ Fin n :=
    Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)
  let eSym : Sym {j : Fin n // j ∈ (Finset.univ : Finset (Fin n))} k ≃ Sym (Fin n) k :=
    { toFun := Sym.map e
      invFun := Sym.map e.symm
      left_inv := fun s => by
        apply Sym.ext
        change (s.1.map e).map e.symm = s.1
        simp [Multiset.map_map, e]
      right_inv := fun s => by
        apply Sym.ext
        change (s.1.map e.symm).map e = s.1
        simp [Multiset.map_map, e] }
  refine Fintype.sum_equiv eSym _ _ (fun s => ?_)
  change (s.1.map (fun j => z j.1)).prod =
    (MvPolynomial.eval z) ((s.1.map e).map MvPolynomial.X).prod
  simp only [map_multiset_prod, Multiset.map_map, Function.comp_def, MvPolynomial.eval_X, e]
  rfl

private lemma evalHZ_univ {n : ℕ} (z : Fin n → ℂ) (k : ℤ) :
    evalHZ z Finset.univ k =
      if k < 0 then 0 else MvPolynomial.eval z (MvPolynomial.hsymm (Fin n) ℂ k.toNat) := by
  unfold evalHZ
  split_ifs
  · rfl
  · exact evalH_univ z k.toNat

private lemma evalH_zero {n : ℕ} (z : Fin n → ℂ) (S : Finset (Fin n)) :
    evalH z S 0 = 1 := by
  unfold evalH
  have huniq : (Finset.univ : Finset (Sym {j : Fin n // j ∈ S} 0)) = {Sym.nil} := by
    ext s
    simp [Sym.eq_nil_of_card_zero]
  rw [huniq]
  simp

private lemma evalH_empty {n : ℕ} (z : Fin n → ℂ) (k : ℕ) :
    evalH z ∅ k = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp [evalH_zero]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    unfold evalH
    apply Finset.sum_eq_zero
    intro s _
    have hmem := s.2
    obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp (by rw [hmem]; omega)
    exact (Finset.notMem_empty x.1 x.2).elim

private lemma evalH_singleton {n : ℕ} (z : Fin n → ℂ) (a : Fin n) (k : ℕ) :
    evalH z {a} k = (z a) ^ k := by
  unfold evalH
  let x : {j : Fin n // j ∈ ({a} : Finset (Fin n))} := ⟨a, Finset.mem_singleton_self a⟩
  have huniq : ∀ s : Sym {j : Fin n // j ∈ ({a} : Finset (Fin n))} k,
      s = Sym.replicate k x := by
    intro s
    apply Sym.ext
    have hsub : ∀ u ∈ s.1, u = x := fun u _ => Subtype.ext (Finset.mem_singleton.mp u.2)
    change s.1 = Multiset.replicate k x
    rw [Multiset.eq_replicate]
    exact ⟨s.2, hsub⟩
  have huniv : (Finset.univ : Finset (Sym {j : Fin n // j ∈ ({a} : Finset (Fin n))} k)) =
      {Sym.replicate k x} := by
    ext s
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact huniq s
  rw [huniv, Finset.sum_singleton]
  simp [Sym.replicate, x]

private lemma evalH_insert_succ {n : ℕ} (z : Fin n → ℂ) {S : Finset (Fin n)} {a : Fin n}
    (ha : a ∉ S) (k : ℕ) :
    evalH z (insert a S) (k + 1) = z a * evalH z (insert a S) k + evalH z S (k + 1) := by
  classical
  let α := {j : Fin n // j ∈ insert a S}
  let β := {j : Fin n // j ∈ S}
  let a' : α := ⟨a, Finset.mem_insert_self a S⟩
  unfold evalH
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Sym α (k + 1))) (fun s => a' ∈ s)]
  congr 1
  · rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun s _ => Sym.cons a' s) ?_ ?_ ?_ ?_
    · intro s _
      simp [Sym.mem_cons]
    · intro s₁ _ s₂ _ h
      exact (Sym.cons_inj_right a' s₁ s₂).mp h
    · intro s hs
      have hmem : a' ∈ s := (Finset.mem_filter.mp hs).2
      exact ⟨s.erase a' hmem, Finset.mem_univ _, Sym.cons_erase hmem⟩
    · intro s _
      simp [Sym.cons, a']
  · let incl : β → α := fun j => ⟨j.1, Finset.mem_insert_of_mem j.2⟩
    have hincl : Function.Injective incl := fun x y h =>
      Subtype.ext (congrArg (Subtype.val : α → Fin n) h)
    symm
    refine Finset.sum_bij (fun s _ => s.map incl) ?_ ?_ ?_ ?_
    · intro s _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hmem
      obtain ⟨j, _, hj⟩ := Sym.mem_map.mp hmem
      have : j.1 = a := congrArg Subtype.val hj
      exact ha (this ▸ j.2)
    · intro s₁ _ s₂ _ h
      apply Sym.ext
      exact Multiset.map_injective hincl (congrArg Subtype.val h)
    · intro s hs
      have hnot : a' ∉ s := (Finset.mem_filter.mp hs).2
      have hsub : ∀ x ∈ s.1, x.1 ∈ S := by
        intro x hx
        rcases Finset.mem_insert.mp x.2 with hxa | hxS
        · exfalso
          apply hnot
          have : x = a' := Subtype.ext hxa
          exact this ▸ hx
        · exact hxS
      let m : Multiset β := s.1.pmap (fun x hx => ⟨x.1, hx⟩) hsub
      have hmcard : Multiset.card m = k + 1 := by
        rw [Multiset.card_pmap, s.2]
      refine ⟨⟨m, hmcard⟩, Finset.mem_univ _, ?_⟩
      apply Subtype.ext
      change (m.map incl) = s.1
      dsimp only [m]
      have hpmap : ∀ (l : Multiset α) (hl : ∀ x ∈ l, x.1 ∈ S),
          (l.pmap (fun x hx => (⟨x.1, hx⟩ : β)) hl).map incl = l := by
        intro l
        induction l using Multiset.induction_on with
        | empty => intro _; simp
        | cons x l ih =>
          intro hl
          simp only [Multiset.pmap_cons, Multiset.map_cons, incl, Subtype.coe_eta]
          congr 1
          exact ih (fun y hy => hl y (Multiset.mem_cons_of_mem hy))
      exact hpmap s.1 hsub
    · intro s _
      change (s.1.map (fun j => z j.1)).prod = ((s.1.map incl).map (fun j => z j.1)).prod
      rw [Multiset.map_map]
      rfl

private lemma evalHZ_insert_sub {n : ℕ} (z : Fin n → ℂ) {S : Finset (Fin n)} {a : Fin n}
    (ha : a ∉ S) (k : ℤ) :
    evalHZ z (insert a S) k - z a * evalHZ z (insert a S) (k - 1) = evalHZ z S k := by
  unfold evalHZ
  by_cases hk0 : k < 0
  · have hk1 : k - 1 < 0 := by omega
    simp [hk0, hk1]
  · by_cases hk : k = 0
    · subst hk
      simp [evalH_zero]
    · have hkpos : 0 < k := by omega
      have hk1 : ¬ k - 1 < 0 := by omega
      have hto : k.toNat = (k - 1).toNat + 1 := by omega
      simp only [hk0, hk1, ↓reduceIte, hto]
      rw [evalH_insert_succ z ha]
      ring

private lemma evalE_zero {n : ℕ} (z : Fin n → ℂ) (S : Finset (Fin n)) :
    evalE z S 0 = 1 := by
  simp [evalE]

private lemma evalE_empty {n : ℕ} (z : Fin n → ℂ) (k : ℕ) :
    evalE z ∅ k = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp [evalE_zero]
  | succ k =>
    simp [evalE, Finset.powersetCard_eq_empty.mpr (by simp : (∅ : Finset (Fin n)).card < k + 1)]

private lemma evalE_gt {n : ℕ} (z : Fin n → ℂ) (S : Finset (Fin n)) {k : ℕ} (hk : S.card < k) :
    evalE z S k = 0 := by
  simp [evalE, Finset.powersetCard_eq_empty.mpr hk]

private lemma evalE_card {n : ℕ} (z : Fin n → ℂ) (S : Finset (Fin n)) :
    evalE z S S.card = ∏ j ∈ S, z j := by
  simp [evalE]

private lemma evalE_insert_succ {n : ℕ} (z : Fin n → ℂ) {S : Finset (Fin n)} {a : Fin n}
    (ha : a ∉ S) (k : ℕ) :
    evalE z (insert a S) (k + 1) = evalE z S (k + 1) + z a * evalE z S k := by
  unfold evalE
  rw [Finset.powersetCard_succ_insert ha, Finset.sum_union]
  · congr 1
    rw [Finset.sum_image, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun s hs => ?_
      have has : a ∉ s := fun h => ha ((Finset.mem_powersetCard.mp hs).1 h)
      rw [Finset.prod_insert has]
    · intro s₁ hs₁ s₂ hs₂ h
      have h1 : a ∉ s₁ := fun h' => ha ((Finset.mem_powersetCard.mp hs₁).1 h')
      have h2 : a ∉ s₂ := fun h' => ha ((Finset.mem_powersetCard.mp hs₂).1 h')
      have := congrArg (fun t => t.erase a) h
      simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
  · rw [Finset.disjoint_left]
    intro s hs1 hs2
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs2
    exact ha ((Finset.mem_powersetCard.mp hs1).1 (Finset.mem_insert_self a t))

/-- Core cancellation identity: alternating convolution of `evalE` on `T` and `evalHZ` on `S`
yields `evalHZ` on `S \ T`. -/
private lemma evalE_evalHZ_cancel {n : ℕ} (z : Fin n → ℂ) (S T : Finset (Fin n)) (hTS : T ⊆ S) :
    ∀ N : ℤ,
      ∑ r ∈ Finset.range (T.card + 1), (-1 : ℂ) ^ r * evalE z T r * evalHZ z S (N - r) =
        evalHZ z (S \ T) N := by
  induction T using Finset.induction_on with
  | empty =>
    intro N
    simp [evalE_zero]
  | insert a T ha ih =>
    intro N
    have hTS' : T ⊆ S := (Finset.subset_insert a T).trans hTS
    have haS : a ∈ S := hTS (Finset.mem_insert_self a T)
    rw [Finset.card_insert_of_notMem ha]
    rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, evalE_zero, Nat.cast_zero, sub_zero]
    have hsplit :
        ∑ r ∈ Finset.range (T.card + 1),
          (-1 : ℂ) ^ (r + 1) * evalE z (insert a T) (r + 1) * evalHZ z S (N - ↑(r + 1)) =
        (∑ r ∈ Finset.range (T.card + 1),
          (-1 : ℂ) ^ (r + 1) * evalE z T (r + 1) * evalHZ z S (N - ↑(r + 1))) -
        z a * (∑ r ∈ Finset.range (T.card + 1),
          (-1 : ℂ) ^ r * evalE z T r * evalHZ z S ((N - 1) - ↑r)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [evalE_insert_succ z ha r, pow_succ]
      have hsub : (N : ℤ) - ↑(r + 1) = (N - 1) - ↑r := by push_cast; ring
      rw [hsub]
      ring
    rw [hsplit]
    have hfirst :
        (∑ r ∈ Finset.range (T.card + 1),
          (-1 : ℂ) ^ (r + 1) * evalE z T (r + 1) * evalHZ z S (N - ↑(r + 1))) + evalHZ z S N =
        ∑ r ∈ Finset.range (T.card + 1), (-1 : ℂ) ^ r * evalE z T r * evalHZ z S (N - ↑r) := by
      have hlast : evalE z T (T.card + 1) = 0 := evalE_gt z T (Nat.lt_succ_self _)
      have htop :
          ∑ r ∈ Finset.range (T.card + 1),
            (-1 : ℂ) ^ (r + 1) * evalE z T (r + 1) * evalHZ z S (N - ↑(r + 1)) =
          ∑ r ∈ Finset.range T.card,
            (-1 : ℂ) ^ (r + 1) * evalE z T (r + 1) * evalHZ z S (N - ↑(r + 1)) := by
        rw [Finset.sum_range_succ, hlast]
        simp
      rw [htop, Finset.sum_range_succ']
      simp [evalE_zero]
    have hcomb :
        ((∑ r ∈ Finset.range (T.card + 1),
          (-1 : ℂ) ^ (r + 1) * evalE z T (r + 1) * evalHZ z S (N - ↑(r + 1))) -
        z a * (∑ r ∈ Finset.range (T.card + 1),
          (-1 : ℂ) ^ r * evalE z T r * evalHZ z S ((N - 1) - ↑r))) + evalHZ z S N =
        (∑ r ∈ Finset.range (T.card + 1), (-1 : ℂ) ^ r * evalE z T r * evalHZ z S (N - ↑r)) -
        z a * (∑ r ∈ Finset.range (T.card + 1),
          (-1 : ℂ) ^ r * evalE z T r * evalHZ z S ((N - 1) - ↑r)) := by
      rw [← hfirst]
      ring
    rw [hcomb, ih hTS' N, ih hTS' (N - 1)]
    have hsd : S \ T = insert a (S \ insert a T) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      by_cases hxa : x = a
      · subst hxa; simp [haS, ha]
      · simp [hxa]
    have hanot : a ∉ S \ insert a T := by simp
    rw [hsd]
    exact evalHZ_insert_sub z hanot N

/-- Specialization to `T = univ.erase a`: inner product against `C` gives powers `z a ^ N`. -/
private lemma evalE_erase_evalHZ {n : ℕ} (z : Fin n → ℂ) (a : Fin n) (N : ℕ) :
    ∑ j : Fin n,
      evalHZ z Finset.univ ((N : ℤ) - ((n - 1 - j.val : ℕ) : ℤ)) *
        ((-1 : ℂ) ^ (n - 1 - j.val) * evalE z (Finset.univ.erase a) (n - 1 - j.val)) =
      (z a) ^ N := by
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 a)
  have hcard : (Finset.univ.erase a).card + 1 = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    omega
  have hcancel := evalE_evalHZ_cancel z Finset.univ (Finset.univ.erase a) (Finset.subset_univ _) (N : ℤ)
  have hsdiff : (Finset.univ : Finset (Fin n)) \ Finset.univ.erase a = {a} := by
    ext x
    simp [eq_comm]
  rw [hsdiff] at hcancel
  have hrhs : evalHZ z {a} (N : ℤ) = (z a) ^ N := by
    unfold evalHZ
    simp [evalH_singleton]
  rw [hrhs] at hcancel
  rw [← hcancel, hcard]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_equiv (Fin.revPerm) _ _ (fun j => ?_)
  simp only [Fin.revPerm_apply, Fin.val_rev]
  have hsub : n - (j.val + 1) = n - 1 - j.val := by omega
  rw [hsub]
  ring

/-- The full `h`-`e` recurrence on `univ` for `N ≥ 1`. -/
private lemma evalH_recurrence {n : ℕ} (z : Fin n → ℂ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ r ∈ Finset.range n,
      (-1 : ℂ) ^ r * evalE z Finset.univ (r + 1) * evalHZ z Finset.univ ((N : ℤ) - 1 - r) =
      evalH z Finset.univ N := by
  have hcancel := evalE_evalHZ_cancel z Finset.univ Finset.univ (Finset.subset_univ _) (N : ℤ)
  rw [Finset.sdiff_self, Finset.card_univ, Fintype.card_fin] at hcancel
  have hempty : evalHZ z ∅ (N : ℤ) = 0 := by
    unfold evalHZ
    simp [evalH_empty]
    omega
  rw [hempty, Finset.sum_range_succ'] at hcancel
  simp only [pow_zero, one_mul, evalE_zero, Nat.cast_zero, sub_zero] at hcancel
  have hN0 : evalHZ z Finset.univ (N : ℤ) = evalH z Finset.univ N := by
    unfold evalHZ; simp
  rw [hN0] at hcancel
  have hneg :
      ∑ r ∈ Finset.range n,
        (-1 : ℂ) ^ (r + 1) * evalE z Finset.univ (r + 1) * evalHZ z Finset.univ ((N : ℤ) - ↑(r + 1)) =
      -(∑ r ∈ Finset.range n,
        (-1 : ℂ) ^ r * evalE z Finset.univ (r + 1) * evalHZ z Finset.univ ((N : ℤ) - 1 - r)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hsub : (N : ℤ) - ↑(r + 1) = (N : ℤ) - 1 - ↑r := by push_cast; ring
    rw [hsub, pow_succ]
    ring
  rw [hneg] at hcancel
  linear_combination -hcancel

/-- Polynomial reduction identity: `(z a)^n = ∑_{j=0}^{n-1} (-1)^j e_{j+1}(z) (z a)^(n-1-j)`. -/
private lemma pow_eq_sum_evalE {n : ℕ} (z : Fin n → ℂ) (a : Fin n) :
    (z a) ^ n = ∑ j : Fin n, (-1 : ℂ) ^ j.val * evalE z Finset.univ (j.val + 1) *
      (z a) ^ (n - 1 - j.val) := by
  have hprod : ∏ b : Fin n, (z a - z b) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ a) (sub_self _)
  have hexpand : ∀ S : Finset (Fin n),
      ∏ b ∈ S, (z a - z b) =
        ∑ k ∈ Finset.range (S.card + 1), (-1 : ℂ) ^ k * evalE z S k * (z a) ^ (S.card - k) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [evalE_zero]
    | insert b S hb ih =>
      rw [Finset.prod_insert hb, ih, Finset.card_insert_of_notMem hb]
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul, evalE_zero, Nat.sub_zero]
      have hsplit :
          ∑ k ∈ Finset.range (S.card + 1),
            (-1 : ℂ) ^ (k + 1) * evalE z (insert b S) (k + 1) * (z a) ^ (S.card + 1 - (k + 1)) =
          (∑ k ∈ Finset.range (S.card + 1),
            (-1 : ℂ) ^ (k + 1) * evalE z S (k + 1) * (z a) ^ (S.card - k)) -
          z b * (∑ k ∈ Finset.range (S.card + 1),
            (-1 : ℂ) ^ k * evalE z S k * (z a) ^ (S.card - k)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [evalE_insert_succ z hb k, Nat.add_sub_add_right, pow_succ]
        ring
      rw [hsplit]
      have hfirst :
          (∑ k ∈ Finset.range (S.card + 1),
            (-1 : ℂ) ^ (k + 1) * evalE z S (k + 1) * (z a) ^ (S.card - k)) + (z a) ^ (S.card + 1) =
          z a * (∑ k ∈ Finset.range (S.card + 1),
            (-1 : ℂ) ^ k * evalE z S k * (z a) ^ (S.card - k)) := by
        have hlast : evalE z S (S.card + 1) = 0 := evalE_gt z S (Nat.lt_succ_self _)
        rw [Finset.sum_range_succ, hlast]
        simp only [mul_zero, zero_mul, add_zero]
        rw [Finset.mul_sum, Finset.sum_range_succ']
        simp only [pow_zero, one_mul, evalE_zero, Nat.sub_zero]
        have heq :
            ∑ k ∈ Finset.range S.card,
              (-1 : ℂ) ^ (k + 1) * evalE z S (k + 1) * (z a) ^ (S.card - k) =
            ∑ k ∈ Finset.range S.card,
              z a * ((-1 : ℂ) ^ (k + 1) * evalE z S (k + 1) * (z a) ^ (S.card - (k + 1))) := by
          refine Finset.sum_congr rfl fun k hk => ?_
          have hlt : k < S.card := Finset.mem_range.mp hk
          have hexp : S.card - k = (S.card - (k + 1)) + 1 := by omega
          rw [hexp, pow_succ]
          ring
        rw [heq]
        ring
      linear_combination -hfirst
  have huniv := hexpand Finset.univ
  rw [hprod, Finset.card_univ, Fintype.card_fin, Finset.sum_range_succ'] at huniv
  simp only [pow_zero, one_mul, evalE_zero, Nat.sub_zero] at huniv
  have hneg :
      ∑ k ∈ Finset.range n,
        (-1 : ℂ) ^ (k + 1) * evalE z Finset.univ (k + 1) * (z a) ^ (n - (k + 1)) =
      -(∑ j : Fin n, (-1 : ℂ) ^ j.val * evalE z Finset.univ (j.val + 1) * (z a) ^ (n - 1 - j.val)) := by
    rw [← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hexp : n - (j.val + 1) = n - 1 - j.val := by omega
    rw [hexp, pow_succ]
    ring
  rw [hneg] at huniv
  linear_combination -huniv

/-- Explicit coefficients of `X^(m + n - 1) mod ∏_a (X - z_a)` in the basis `X^(n-1-j)`. -/
noncomputable def modCoeff {n : ℕ} (z : Fin n → ℂ) (m : ℕ) (j : Fin n) : ℂ :=
  if m = 0 then (if j.val = 0 then 1 else 0)
  else ∑ t ∈ Finset.range (n - j.val),
    (-1 : ℂ) ^ (j.val + t) * evalE z Finset.univ (j.val + 1 + t) *
      evalHZ z Finset.univ ((m : ℤ) - 1 - t)

private lemma modCoeff_zero_val {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (m : ℕ) :
    modCoeff z m ⟨0, hn⟩ = evalH z Finset.univ m := by
  cases m with
  | zero => simp [modCoeff, evalH_zero]
  | succ m =>
    unfold modCoeff
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.sub_zero, zero_add]
    have hrec := evalH_recurrence z (Nat.succ_pos m)
    rw [← hrec]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [add_comm 1 r]

private lemma modCoeff_last_val {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) {m : ℕ} (hm : 1 ≤ m) :
    modCoeff z m ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ =
      (-1 : ℂ) ^ (n - 1) * (∏ a : Fin n, z a) * evalH z Finset.univ (m - 1) := by
  unfold modCoeff
  have hm0 : m ≠ 0 := by omega
  have hsub : n - (n - 1) = 1 := by omega
  simp only [hm0, ↓reduceIte, hsub, Finset.sum_range_one, add_zero, Nat.cast_zero, sub_zero]
  have hadd : n - 1 + 1 = n := by omega
  have hecard : evalE z Finset.univ n = ∏ a : Fin n, z a := by
    have := evalE_card z Finset.univ
    simpa [Finset.card_univ, Fintype.card_fin] using this
  have hzm : evalHZ z Finset.univ ((m : ℤ) - 1) = evalH z Finset.univ (m - 1) := by
    unfold evalHZ
    rw [if_neg (by omega)]
    congr 1
    omega
  rw [hadd, hecard, hzm]

private lemma modCoeff_succ {n : ℕ} (_hn : 0 < n) (z : Fin n → ℂ) (m : ℕ) (j : Fin n) :
    modCoeff z (m + 1) j =
      evalH z Finset.univ m * ((-1 : ℂ) ^ j.val * evalE z Finset.univ (j.val + 1)) +
        if hj : j.val + 1 < n then modCoeff z m ⟨j.val + 1, hj⟩ else 0 := by
  unfold modCoeff
  simp only [Nat.succ_ne_zero, ↓reduceIte]
  have hrange : n - j.val = (n - (j.val + 1)) + 1 := by omega
  rw [hrange, Finset.sum_range_succ']
  simp only [add_zero, Nat.cast_zero, sub_zero]
  have hterm0 : evalHZ z Finset.univ (((m + 1 : ℕ) : ℤ) - 1) = evalH z Finset.univ m := by
    unfold evalHZ
    rw [if_neg (by omega)]
    congr 1
    omega
  rw [hterm0]
  have h0 : (-1 : ℂ) ^ j.val * evalE z Finset.univ (j.val + 1) * evalH z Finset.univ m =
      evalH z Finset.univ m * ((-1 : ℂ) ^ j.val * evalE z Finset.univ (j.val + 1)) := by ring
  rw [add_comm, h0]
  congr 1
  by_cases hj : j.val + 1 < n
  · simp only [hj, ↓reduceDIte]
    cases m with
    | zero =>
      simp only [↓reduceIte]
      apply Finset.sum_eq_zero
      intro t _
      rw [evalHZ, if_pos (by omega), mul_zero]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      refine Finset.sum_congr rfl fun t _ => ?_
      have h1 : j.val + (t + 1) = j.val + 1 + t := by omega
      have h2 : j.val + 1 + (t + 1) = j.val + 1 + 1 + t := by omega
      have h3 : ((m + 1 + 1 : ℕ) : ℤ) - 1 - ↑(t + 1) = ((m + 1 : ℕ) : ℤ) - 1 - ↑t := by
        push_cast; ring
      rw [h1, h2, h3]
  · simp only [hj, ↓reduceDIte]
    have hzero : n - (j.val + 1) = 0 := by omega
    simp [hzero]

private lemma sum_modCoeff_mul_pow {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (m : ℕ) (a : Fin n) :
    ∑ j : Fin n, modCoeff z m j * (z a) ^ (n - 1 - j.val) = (z a) ^ (m + n - 1) := by
  induction m with
  | zero =>
    have h0 : (0 : ℕ) + n - 1 = n - 1 := by omega
    rw [h0]
    rw [Finset.sum_eq_single ⟨0, hn⟩]
    · simp [modCoeff]
    · intro j _ hj
      have hjv : j.val ≠ 0 := fun h => hj (Fin.ext h)
      simp [modCoeff, hjv]
    · intro h; exact (h (Finset.mem_univ _)).elim
  | succ m ih =>
    have hexp : m + 1 + n - 1 = (m + n - 1) + 1 := by omega
    rw [hexp, pow_succ', ← ih, Finset.mul_sum]
    have hstep :
        ∑ j : Fin n, modCoeff z (m + 1) j * (z a) ^ (n - 1 - j.val) =
        evalH z Finset.univ m * (∑ j : Fin n,
          (-1 : ℂ) ^ j.val * evalE z Finset.univ (j.val + 1) * (z a) ^ (n - 1 - j.val)) +
        ∑ j : Fin n, (if hj : j.val + 1 < n then modCoeff z m ⟨j.val + 1, hj⟩ else 0) *
          (z a) ^ (n - 1 - j.val) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [modCoeff_succ hn z m j]
      ring
    rw [hstep, ← pow_eq_sum_evalE z a]
    -- Split the RHS `∑ j, z a * (modCoeff z m j * z a ^ (n - 1 - j))` at `j = 0` vs `j > 0`
    let j0 : Fin n := ⟨0, hn⟩
    conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
    have hj0_term : z a * (modCoeff z m j0 * (z a) ^ (n - 1 - j0.val)) =
        evalH z Finset.univ m * (z a) ^ n := by
      rw [modCoeff_zero_val hn z m]
      have h1 : n - 1 - j0.val + 1 = n := by dsimp [j0]; omega
      calc z a * (evalH z Finset.univ m * (z a) ^ (n - 1 - j0.val))
          = evalH z Finset.univ m * ((z a) ^ (n - 1 - j0.val) * z a) := by ring
        _ = evalH z Finset.univ m * (z a) ^ (n - 1 - j0.val + 1) := by rw [pow_succ]
        _ = evalH z Finset.univ m * (z a) ^ n := by rw [h1]
    rw [hj0_term]
    congr 1
    let jlast : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jlast)]
    have hlast_zero : (if hj : jlast.val + 1 < n then modCoeff z m ⟨jlast.val + 1, hj⟩ else 0) *
        (z a) ^ (n - 1 - jlast.val) = 0 := by
      have : ¬ jlast.val + 1 < n := by dsimp [jlast]; omega
      simp [this]
    rw [hlast_zero, zero_add]
    refine Finset.sum_bij (fun j hj => ⟨j.val + 1, by
      have hne : j ≠ jlast := (Finset.mem_erase.mp hj).1
      have : j.val ≠ n - 1 := fun h => hne (Fin.ext h)
      omega⟩) ?_ ?_ ?_ ?_
    · intro j hj
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h
      have := congrArg Fin.val h
      simp [j0] at this
    · intro j₁ _ j₂ _ h
      exact Fin.ext (Nat.succ.inj (congrArg Fin.val h))
    · intro j hj
      have hne : j ≠ j0 := (Finset.mem_erase.mp hj).1
      have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
      refine ⟨⟨j.val - 1, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · intro h
        have := congrArg Fin.val h
        dsimp [jlast] at this
        omega
      · exact Fin.ext (by dsimp; omega)
    · intro j hj
      have hne : j ≠ jlast := (Finset.mem_erase.mp hj).1
      have hlt : j.val + 1 < n := by
        have : j.val ≠ n - 1 := fun h => hne (Fin.ext h)
        omega
      simp only [hlt, ↓reduceDIte]
      have hexp' : n - 1 - j.val = (n - 1 - (j.val + 1)) + 1 := by omega
      rw [hexp', pow_succ]
      ring

/-- Reciprocal identity: expressing `(z a)^(-m)` in the basis `(z a)^(n-1-j)`. -/
private lemma sum_modCoeff_inv_mul_pow {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ)
    (hz : ∀ j, z j ≠ 0) (m : ℕ) (a : Fin n) :
    ∑ j : Fin n, modCoeff (fun b => (z b)⁻¹) m j.rev * (z a) ^ (n - 1 - j.val) =
      (z a)⁻¹ ^ m := by
  have h1 := sum_modCoeff_mul_pow hn (fun b => (z b)⁻¹) m a
  have hmul : (z a) ^ (n - 1) * ((z a)⁻¹ ^ (m + n - 1)) = (z a)⁻¹ ^ m := by
    have hexp : m + n - 1 = m + (n - 1) := by omega
    rw [hexp, pow_add]
    calc (z a) ^ (n - 1) * ((z a)⁻¹ ^ m * (z a)⁻¹ ^ (n - 1))
        = (z a)⁻¹ ^ m * ((z a * (z a)⁻¹) ^ (n - 1)) := by rw [mul_pow]; ring
      _ = (z a)⁻¹ ^ m := by rw [mul_inv_cancel₀ (hz a), one_pow, mul_one]
  rw [← hmul, ← h1, Finset.mul_sum]
  refine Fintype.sum_equiv Fin.revPerm _ _ (fun j => ?_)
  simp only [Fin.revPerm_apply, Fin.val_rev]
  have hjle : j.val ≤ n - 1 := by omega
  have hpow : (z a) ^ (n - 1) * (z a)⁻¹ ^ (n - 1 - (n - 1 - j.val)) = (z a) ^ (n - 1 - j.val) := by
    have hsub : n - 1 - (n - 1 - j.val) = j.val := by omega
    have hadd : n - 1 = (n - 1 - j.val) + j.val := by omega
    rw [hsub]
    conv_lhs => rw [hadd, pow_add]
    calc (z a) ^ (n - 1 - j.val) * (z a) ^ j.val * (z a)⁻¹ ^ j.val
        = (z a) ^ (n - 1 - j.val) * ((z a * (z a)⁻¹) ^ j.val) := by rw [mul_pow]; ring
      _ = (z a) ^ (n - 1 - j.val) := by rw [mul_inv_cancel₀ (hz a), one_pow, mul_one]
  have hrev_val : j.rev.val = n - 1 - j.val := by simp [Fin.val_rev]; omega
  calc modCoeff (fun b => (z b)⁻¹) m j.rev * (z a) ^ (n - 1 - j.val)
      = modCoeff (fun b => (z b)⁻¹) m j.rev *
          ((z a) ^ (n - 1) * (z a)⁻¹ ^ (n - 1 - (n - 1 - j.val))) := by rw [hpow]
    _ = (z a) ^ (n - 1) * (modCoeff (fun b => (z b)⁻¹) m j.rev *
          (z a)⁻¹ ^ (n - 1 - j.rev.val)) := by rw [hrev_val]; ring

/-- Determinant of a matrix whose interior rows `1 ≤ i ≤ n - 2` are identity rows equals
the 2x2 determinant of its four corners. -/
private lemma det_corner_matrix {n : ℕ} (hn : 2 ≤ n) (Q : Matrix (Fin n) (Fin n) ℂ)
    (hmid : ∀ i j : Fin n, i.val ≠ 0 → i.val + 1 ≠ n → Q i j = if i = j then 1 else 0) :
    let i0 : Fin n := ⟨0, by omega⟩
    let il : Fin n := ⟨n - 1, by omega⟩
    Q.det = Q i0 i0 * Q il il - Q i0 il * Q il i0 := by
  intro i0 il
  have hi0v : i0.val = 0 := rfl
  have hilv : il.val = n - 1 := rfl
  have hi0l : i0 ≠ il := by
    intro h
    have := congrArg Fin.val h
    rw [hi0v, hilv] at this
    omega
  rw [← Matrix.det_transpose, Matrix.det_apply']
  let s1 : Equiv.Perm (Fin n) := 1
  let s2 : Equiv.Perm (Fin n) := Equiv.swap i0 il
  have hs12 : s1 ≠ s2 := by
    intro h
    have := congrArg (fun p : Equiv.Perm (Fin n) => p i0) h
    simp [s1, s2, Equiv.swap_apply_left] at this
    exact hi0l this
  have hsupport : ∀ σ : Equiv.Perm (Fin n), σ ≠ s1 → σ ≠ s2 →
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, Q i (σ i) = 0 := by
    intro σ h1 h2
    suffices hprod : ∏ i : Fin n, Q i (σ i) = 0 by simp [hprod]
    by_cases hfix : ∀ i : Fin n, i.val ≠ 0 → i.val + 1 ≠ n → σ i = i
    · exfalso
      have hsub : ∀ i : Fin n, i = i0 ∨ i = il ∨ (i.val ≠ 0 ∧ i.val + 1 ≠ n) := by
        intro i
        by_cases h0 : i.val = 0
        · left; exact Fin.ext (by rw [hi0v]; exact h0)
        · by_cases hl : i.val + 1 = n
          · right; left; exact Fin.ext (by rw [hilv]; omega)
          · right; right; exact ⟨h0, hl⟩
      have hi0_img : σ i0 = i0 ∨ σ i0 = il := by
        rcases hsub (σ i0) with h | h | ⟨h0, hl⟩
        · left; exact h
        · right; exact h
        · exfalso
          have := hfix (σ i0) h0 hl
          have hinj := σ.injective this
          have := congrArg Fin.val hinj
          rw [hi0v] at this
          omega
      rcases hi0_img with h00 | h0l
      · apply h1
        apply Equiv.ext
        intro i
        rcases hsub i with rfl | rfl | ⟨ha, hb⟩
        · simpa [s1] using h00
        · rcases hsub (σ il) with h | h | ⟨ha, hb⟩
          · exfalso; exact hi0l (σ.injective (h00.trans h.symm))
          · simpa [s1] using h
          · exfalso
            have := σ.injective (hfix (σ il) ha hb)
            have := congrArg Fin.val this
            rw [hilv] at this
            omega
        · simpa [s1] using hfix i ha hb
      · apply h2
        apply Equiv.ext
        intro i
        rcases hsub i with rfl | rfl | ⟨ha, hb⟩
        · simp [s2, h0l]
        · simp only [s2, Equiv.swap_apply_right]
          rcases hsub (σ il) with h | h | ⟨ha, hb⟩
          · exact h
          · exfalso; exact hi0l (σ.injective (h0l.trans h.symm))
          · exfalso
            have := σ.injective (hfix (σ il) ha hb)
            have := congrArg Fin.val this
            rw [hilv] at this
            omega
        · have hi0 : i ≠ i0 := fun h => ha (by rw [← hi0v]; exact congrArg Fin.val h)
          have hil : i ≠ il := fun h => hb (by have := congrArg Fin.val h; rw [hilv] at this; omega)
          rw [hfix i ha hb, Equiv.swap_apply_of_ne_of_ne hi0 hil]
    · push Not at hfix
      obtain ⟨i, ha, hb, hne⟩ := hfix
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [hmid i (σ i) ha hb, if_neg (Ne.symm hne)]
  have hsum :
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, Q i (σ i) =
        ((Equiv.Perm.sign s1 : ℤ) : ℂ) * ∏ i : Fin n, Q i (s1 i) +
        ((Equiv.Perm.sign s2 : ℤ) : ℂ) * ∏ i : Fin n, Q i (s2 i) := by
    rw [← Finset.sum_subset (Finset.subset_univ ({s1, s2} : Finset (Equiv.Perm (Fin n))))]
    · rw [Finset.sum_pair hs12]
    · intro σ _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hsupport σ hnot.1 hnot.2
  change ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, Q i (σ i) = _
  rw [hsum]
  have hp1 : ∏ i : Fin n, Q i (s1 i) = Q i0 i0 * Q il il := by
    rw [← Finset.prod_subset (Finset.subset_univ ({i0, il} : Finset (Fin n)))]
    · rw [Finset.prod_pair hi0l]; rfl
    · intro i _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have ha : i.val ≠ 0 := fun h => hnot.1 (Fin.ext (by rw [hi0v]; exact h))
      have hb : i.val + 1 ≠ n := fun h => hnot.2 (Fin.ext (by rw [hilv]; omega))
      simp [s1, hmid i i ha hb]
  have hp2 : ∏ i : Fin n, Q i (s2 i) = Q i0 il * Q il i0 := by
    rw [← Finset.prod_subset (Finset.subset_univ ({i0, il} : Finset (Fin n)))]
    · rw [Finset.prod_pair hi0l]
      simp [s2, Equiv.swap_apply_left, Equiv.swap_apply_right]
    · intro i _ hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have ha : i.val ≠ 0 := fun h => hnot.1 (Fin.ext (by rw [hi0v]; exact h))
      have hb : i.val + 1 ≠ n := fun h => hnot.2 (Fin.ext (by rw [hilv]; omega))
      rw [show s2 i = i from Equiv.swap_apply_of_ne_of_ne hnot.1 hnot.2]
      simp [hmid i i ha hb]
  rw [hp1, hp2]
  have hs1sign : ((Equiv.Perm.sign s1 : ℤ) : ℂ) = 1 := by simp [s1]
  have hs2sign : ((Equiv.Perm.sign s2 : ℤ) : ℂ) = -1 := by
    simp [s2, Equiv.Perm.sign_swap hi0l]
  rw [hs1sign, hs2sign]
  ring

/-- The algebraic identity multiplied by the Vandermonde determinant (holds for all nonzero `z`). -/
private lemma schurValue_mul_vandermonde {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (hm : 1 ≤ m)
    (z : Fin n → ℂ) (hz : ∀ j, z j ≠ 0) :
    let V : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i a => (z a) ^ (n - 1 - i.val)
    schurValue m z * V.det =
      ((∏ j : Fin n, z j) ^ m *
        (evalH z Finset.univ m * evalH (fun j => (z j)⁻¹) Finset.univ m -
          evalH z Finset.univ (m - 1) * evalH (fun j => (z j)⁻¹) Finset.univ (m - 1))) * V.det := by
  intro V
  have hn0 : 0 < n := by omega
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
    evalHZ z Finset.univ ((rowLength m i : ℤ) - (i.val : ℤ) + (j.val : ℤ))
  have hMdet : M.det = schurValue m z := by
    unfold schurValue
    congr 1
    ext i j
    exact evalHZ_univ z _
  let M0 : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
    evalHZ z Finset.univ ((j.val : ℤ) - (i.val : ℤ))
  let C : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j a =>
    (-1 : ℂ) ^ (n - 1 - j.val) * evalE z (Finset.univ.erase a) (n - 1 - j.val)
  have hM0_ut : M0.IsUpperTriangular := by
    intro i j hij
    dsimp [M0, evalHZ]
    have hlt : (j.val : ℤ) - (i.val : ℤ) < 0 := by
      have : j.val < i.val := hij
      omega
    simp [hlt]
  have hM0_det : M0.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hM0_ut]
    apply Finset.prod_eq_one
    intro i _
    simp [M0, evalHZ, evalH_zero]
  have hM0C : M0 * C = V := by
    ext i a
    rw [Matrix.mul_apply]
    change ∑ j : Fin n, M0 i j * C j a = (z a) ^ (n - 1 - i.val)
    have h := evalE_erase_evalHZ z a (n - 1 - i.val)
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [M0, C]
    congr 1
    have hsub : (j.val : ℤ) - (i.val : ℤ) =
        ((n - 1 - i.val : ℕ) : ℤ) - ((n - 1 - j.val : ℕ) : ℤ) := by omega
    rw [hsub]
  have hCdet : C.det = V.det := by
    have := congrArg Matrix.det hM0C
    rw [Matrix.det_mul, hM0_det, one_mul] at this
    exact this
  let A : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i a =>
    (z a) ^ (rowLength m i + (n - 1 - i.val))
  have hMC : M * C = A := by
    ext i a
    rw [Matrix.mul_apply]
    change ∑ j : Fin n, M i j * C j a = (z a) ^ (rowLength m i + (n - 1 - i.val))
    have h := evalE_erase_evalHZ z a (rowLength m i + (n - 1 - i.val))
    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [M, C]
    congr 1
    have hsub : (rowLength m i : ℤ) - (i.val : ℤ) + (j.val : ℤ) =
        (rowLength m i : ℤ) + ((n - 1 - i.val : ℕ) : ℤ) - ((n - 1 - j.val : ℕ) : ℤ) := by
      omega
    rw [hsub]
  let B : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i a =>
    if i.val = 0 then (z a) ^ (m + n - 1)
    else if i.val + 1 = n then (z a)⁻¹ ^ m
    else (z a) ^ (n - 1 - i.val)
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun a => (z a) ^ m)
  have hBD : B * D = A := by
    ext i a
    rw [Matrix.mul_diagonal]
    dsimp [B, A, rowLength]
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte, Nat.sub_zero]
      rw [← pow_add]
      congr 1
      omega
    · by_cases hl : i.val + 1 = n
      · simp only [h0, hl, ↓reduceIte]
        have hsub0 : n - 1 - i.val = 0 := by omega
        rw [hsub0, add_zero, pow_zero, ← mul_pow, inv_mul_cancel₀ (hz a), one_pow]
      · simp only [h0, hl, ↓reduceIte]
        rw [← pow_add]
        congr 1
        omega
  let Q : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
    if i.val = 0 then modCoeff z m j
    else if i.val + 1 = n then modCoeff (fun b => (z b)⁻¹) m j.rev
    else if i = j then 1 else 0
  have hQV : Q * V = B := by
    ext i a
    rw [Matrix.mul_apply]
    dsimp [Q, B]
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceIte]
      exact sum_modCoeff_mul_pow hn0 z m a
    · by_cases hl : i.val + 1 = n
      · simp only [h0, hl, ↓reduceIte]
        exact sum_modCoeff_inv_mul_pow hn0 z hz m a
      · simp only [h0, hl, ↓reduceIte]
        simp [V]
  have hQdet : Q.det =
      evalH z Finset.univ m * evalH (fun j => (z j)⁻¹) Finset.univ m -
        evalH z Finset.univ (m - 1) * evalH (fun j => (z j)⁻¹) Finset.univ (m - 1) := by
    have hmid : ∀ i j : Fin n, i.val ≠ 0 → i.val + 1 ≠ n → Q i j = if i = j then 1 else 0 := by
      intro i j ha hb
      simp [Q, ha, hb]
    have hc := det_corner_matrix hn Q hmid
    dsimp only at hc
    rw [hc]
    let i0 : Fin n := ⟨0, hn0⟩
    let il : Fin n := ⟨n - 1, Nat.sub_lt hn0 Nat.one_pos⟩
    have h0ne : ¬ (n - 1 = 0) := by omega
    have h1eq : n - 1 + 1 = n := by omega
    have hq00 : Q i0 i0 = evalH z Finset.univ m := by
      simp only [Q, Matrix.of_apply, i0, ↓reduceIte]
      exact modCoeff_zero_val hn0 z m
    have hq0l : Q i0 il = (-1 : ℂ) ^ (n - 1) * (∏ a : Fin n, z a) * evalH z Finset.univ (m - 1) := by
      simp only [Q, Matrix.of_apply, i0, ↓reduceIte]
      exact modCoeff_last_val hn0 z hm
    have hqll : Q il il = evalH (fun j => (z j)⁻¹) Finset.univ m := by
      have hrev : il.rev = i0 := Fin.ext (by simp [il, i0]; omega)
      simp only [Q, Matrix.of_apply, il, h0ne, h1eq, ↓reduceIte]
      rw [hrev]
      exact modCoeff_zero_val hn0 (fun j => (z j)⁻¹) m
    have hql0 : Q il i0 = (-1 : ℂ) ^ (n - 1) * (∏ a : Fin n, (z a)⁻¹) *
        evalH (fun j => (z j)⁻¹) Finset.univ (m - 1) := by
      have hrev : i0.rev = il := Fin.ext (by simp [il, i0])
      simp only [Q, Matrix.of_apply, il, h0ne, h1eq, ↓reduceIte]
      rw [hrev]
      exact modCoeff_last_val hn0 (fun j => (z j)⁻¹) hm
    rw [hq00, hq0l, hqll, hql0]
    have hPinv : (∏ a : Fin n, z a) * (∏ a : Fin n, (z a)⁻¹) = 1 := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro a _
      exact mul_inv_cancel₀ (hz a)
    have hsign : ((-1 : ℂ) ^ (n - 1)) * ((-1 : ℂ) ^ (n - 1)) = 1 := by
      rw [← mul_pow]
      norm_num
    calc evalH z Finset.univ m * evalH (fun j => (z j)⁻¹) Finset.univ m -
          (-1 : ℂ) ^ (n - 1) * (∏ a : Fin n, z a) * evalH z Finset.univ (m - 1) *
            ((-1 : ℂ) ^ (n - 1) * (∏ a : Fin n, (z a)⁻¹) *
              evalH (fun j => (z j)⁻¹) Finset.univ (m - 1))
        = evalH z Finset.univ m * evalH (fun j => (z j)⁻¹) Finset.univ m -
          (((-1 : ℂ) ^ (n - 1) * (-1 : ℂ) ^ (n - 1)) *
            ((∏ a : Fin n, z a) * (∏ a : Fin n, (z a)⁻¹))) *
            (evalH z Finset.univ (m - 1) * evalH (fun j => (z j)⁻¹) Finset.univ (m - 1)) := by ring
      _ = evalH z Finset.univ m * evalH (fun j => (z j)⁻¹) Finset.univ m -
          evalH z Finset.univ (m - 1) * evalH (fun j => (z j)⁻¹) Finset.univ (m - 1) := by
            rw [hsign, hPinv]; ring
  have hDdet : D.det = (∏ j : Fin n, z j) ^ m := by
    rw [Matrix.det_diagonal, Finset.prod_pow]
  calc schurValue m z * V.det
      = M.det * C.det := by rw [hMdet, hCdet]
    _ = (M * C).det := (Matrix.det_mul M C).symm
    _ = A.det := by rw [hMC]
    _ = (B * D).det := by rw [hBD]
    _ = B.det * D.det := Matrix.det_mul B D
    _ = (Q * V).det * D.det := by rw [hQV]
    _ = (Q.det * V.det) * D.det := by rw [Matrix.det_mul]
    _ = (D.det * Q.det) * V.det := by ring
    _ = _ := by rw [hDdet, hQdet]

/-- Nonvanishing of our reversed-row Vandermonde matrix when `z` is injective. -/
private lemma reversed_vandermonde_det_ne_zero {n : ℕ} {z : Fin n → ℂ}
    (hinj : Function.Injective z) :
    (Matrix.of fun i a : Fin n => (z a) ^ (n - 1 - i.val)).det ≠ 0 := by
  let V : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i a : Fin n => (z a) ^ (n - 1 - i.val)
  have hrel : V = (Matrix.vandermonde z).transpose.submatrix Fin.rev id := by
    ext i a
    simp only [V, Matrix.of_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
      Matrix.vandermonde_apply, id_eq, Fin.val_rev]
    congr 1
    omega
  change V.det ≠ 0
  rw [hrel]
  have hdet : ((Matrix.vandermonde z).transpose.submatrix Fin.rev id).det =
      ((Equiv.Perm.sign (Fin.revPerm (n := n)) : ℤ) : ℂ) * (Matrix.vandermonde z).det := by
    change ((Matrix.vandermonde z).transpose.submatrix (Fin.revPerm (n := n)) id).det = _
    rw [Matrix.det_permute, Matrix.det_transpose]
  rw [hdet]
  refine mul_ne_zero ?_ (Matrix.det_vandermonde_ne_zero_iff.mpr hinj)
  have hsign := Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := n)))
  rcases hsign with h | h <;> simp [h]

private lemma continuous_evalH {n : ℕ} (k : ℕ) :
    Continuous (fun u : Fin n → ℂ => evalH u Finset.univ k) := by
  unfold evalH
  refine continuous_finsetSum _ fun s _ => ?_
  induction s.1 using Multiset.induction_on with
  | empty => simpa using continuous_const
  | cons a l ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (continuous_apply a.1).mul ih

private lemma continuous_schurValue {n : ℕ} (m : ℕ) :
    Continuous (fun u : Fin n → ℂ => schurValue m u) := by
  have heq : (fun u : Fin n → ℂ => schurValue m u) =
      fun u => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : Fin n, evalHZ u Finset.univ
            ((rowLength m (σ i) : ℤ) - ((σ i).val : ℤ) + (i.val : ℤ)) := by
    ext u
    let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j =>
      evalHZ u Finset.univ ((rowLength m i : ℤ) - (i.val : ℤ) + (j.val : ℤ))
    have hM : schurValue m u = M.det := by
      unfold schurValue
      congr 1
      ext i j
      exact (evalHZ_univ u _).symm
    rw [hM, Matrix.det_apply']
    rfl
  rw [heq]
  refine continuous_finsetSum _ fun σ _ => continuous_const.mul ?_
  refine continuous_finsetProd _ fun i _ => ?_
  unfold evalHZ
  split_ifs
  · exact continuous_const
  · exact continuous_evalH _

/-- Linear perturbation of a nowhere-zero `z : Fin n → ℂ` making it injective and nowhere-zero
for all sufficiently small positive `t`. -/
private lemma exists_good_perturbation {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ)
    (hz : ∀ j, z j ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ t : ℝ, 0 < t → t < δ →
        (∀ j : Fin n, z j + (t : ℂ) * (j.val : ℂ) ≠ 0) ∧
          Function.Injective (fun j : Fin n => z j + (t : ℂ) * (j.val : ℂ)) := by
  let posVals : Finset ℝ :=
    (Finset.univ.image (fun j : Fin n => ‖z j‖ / ((n : ℝ) + 1))) ∪
    (((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => z p.1 ≠ z p.2)).image
      (fun p => ‖z p.1 - z p.2‖ / ((n : ℝ) + 1)))
  have hpos_ne : posVals.Nonempty :=
    ⟨‖z ⟨0, by omega⟩‖ / ((n : ℝ) + 1),
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  let δ : ℝ := posVals.min' hpos_ne
  refine ⟨δ, ?_, ?_⟩
  · rw [Finset.lt_min'_iff]
    intro x hx
    rcases Finset.mem_union.mp hx with h1 | h2
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h1
      exact div_pos (norm_pos_iff.mpr (hz j)) (by positivity)
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h2
      have hne : z p.1 ≠ z p.2 := (Finset.mem_filter.mp hp).2
      exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) (by positivity)
  · intro t ht0 htδ
    constructor
    · intro j
      have hle : δ ≤ ‖z j‖ / ((n : ℝ) + 1) :=
        Finset.min'_le _ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      have hlt : t * (j.val : ℝ) < ‖z j‖ := by
        have hjn : (j.val : ℝ) < (n : ℝ) + 1 := by exact_mod_cast Nat.lt_succ_of_lt j.isLt
        have h1 : t < ‖z j‖ / ((n : ℝ) + 1) := htδ.trans_le hle
        have h2 : t * ((n : ℝ) + 1) < ‖z j‖ := (lt_div_iff₀ (by positivity)).mp h1
        have h3 : t * (j.val : ℝ) < t * ((n : ℝ) + 1) := mul_lt_mul_of_pos_left hjn ht0
        linarith
      intro hzero
      have hnorm : ‖z j‖ = ‖(t : ℂ) * (j.val : ℂ)‖ := by
        have : z j = -((t : ℂ) * (j.val : ℂ)) := eq_neg_of_add_eq_zero_left hzero
        rw [this, norm_neg]
      have hnorm2 : ‖(t : ℂ) * (j.val : ℂ)‖ = t * (j.val : ℝ) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le, Complex.norm_natCast]
      linarith
    · intro a b hab
      by_contra hne
      by_cases hzab : z a = z b
      · have hdiff : (t : ℂ) * ((a.val : ℂ) - (b.val : ℂ)) = 0 := by
          have : z a + (t : ℂ) * (a.val : ℂ) = z b + (t : ℂ) * (b.val : ℂ) := hab
          rw [hzab] at this
          linear_combination this
        have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0.ne'
        have habC : (a.val : ℂ) - (b.val : ℂ) = 0 := (mul_eq_zero.mp hdiff).resolve_left htC
        have : a.val = b.val := by exact_mod_cast sub_eq_zero.mp habC
        exact hne (Fin.ext this)
      · have hle : δ ≤ ‖z a - z b‖ / ((n : ℝ) + 1) :=
          Finset.min'_le _ _ (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ (a, b), hzab⟩)))
        have hdiff : z a - z b = (t : ℂ) * ((b.val : ℂ) - (a.val : ℂ)) := by
          have : z a + (t : ℂ) * (a.val : ℂ) = z b + (t : ℂ) * (b.val : ℂ) := hab
          linear_combination this
        have hnorm : ‖z a - z b‖ ≤ t * (n : ℝ) := by
          rw [hdiff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
          have hba : ‖(b.val : ℂ) - (a.val : ℂ)‖ ≤ (n : ℝ) := by
            have hcast : (b.val : ℂ) - (a.val : ℂ) = Complex.ofReal ((b.val : ℝ) - (a.val : ℝ)) := by
              simp
            rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_le]
            have ha : (a.val : ℝ) ≤ n := by exact_mod_cast a.isLt.le
            have hb : (b.val : ℝ) ≤ n := by exact_mod_cast b.isLt.le
            constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a.val, Nat.cast_nonneg (α := ℝ) b.val]
          exact mul_le_mul_of_nonneg_left hba ht0.le
        have h1 : t * ((n : ℝ) + 1) < ‖z a - z b‖ :=
          (lt_div_iff₀ (by positivity)).mp (htδ.trans_le hle)
        nlinarith

private lemma continuousAt_evalH_inv {n : ℕ} (k : ℕ) {z : Fin n → ℂ} (hz : ∀ j, z j ≠ 0) :
    ContinuousAt (fun u : Fin n → ℂ => evalH (fun j => (u j)⁻¹) Finset.univ k) z := by
  unfold evalH
  have hterm : ∀ s : Sym {j : Fin n // j ∈ (Finset.univ : Finset (Fin n))} k,
      ContinuousAt (fun u : Fin n → ℂ => (s.1.map (fun j => (u j.1)⁻¹)).prod) z := by
    intro s
    induction s.1 using Multiset.induction_on with
    | empty => simpa using continuousAt_const
    | cons a l ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact ((continuousAt_apply a.1 z).inv₀ (hz a.1)).mul ih
  classical
  have hsum : ∀ (S : Finset (Sym {j : Fin n // j ∈ (Finset.univ : Finset (Fin n))} k)),
      ContinuousAt (fun u : Fin n → ℂ => ∑ s ∈ S, (s.1.map (fun j => (u j.1)⁻¹)).prod) z := by
    intro S
    induction S using Finset.induction_on with
    | empty => simpa using continuousAt_const
    | insert a S ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hterm a).add ih
  exact hsum Finset.univ

/-- Exact algebraic identity for `schurValue` at all nowhere-zero `z : Fin n → ℂ`. -/
private lemma schurValue_eq_evalH {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (hm : 1 ≤ m)
    (z : Fin n → ℂ) (hz : ∀ j, z j ≠ 0) :
    schurValue m z =
      (∏ j : Fin n, z j) ^ m *
        (evalH z Finset.univ m * evalH (fun j => (z j)⁻¹) Finset.univ m -
          evalH z Finset.univ (m - 1) * evalH (fun j => (z j)⁻¹) Finset.univ (m - 1)) := by
  have hinj_case : ∀ w : Fin n → ℂ, (∀ j, w j ≠ 0) → Function.Injective w →
      schurValue m w =
        (∏ j : Fin n, w j) ^ m *
          (evalH w Finset.univ m * evalH (fun j => (w j)⁻¹) Finset.univ m -
            evalH w Finset.univ (m - 1) * evalH (fun j => (w j)⁻¹) Finset.univ (m - 1)) := by
    intro w hw hinj
    have hmul := schurValue_mul_vandermonde hn m hm w hw
    exact mul_right_cancel₀ (reversed_vandermonde_det_ne_zero hinj) hmul
  let w : ℝ → Fin n → ℂ := fun t j => z j + (t : ℂ) * (j.val : ℂ)
  have hw_cont : Continuous w := by
    rw [continuous_pi_iff]
    intro j
    exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hw0 : w 0 = z := by
    ext j; simp [w]
  obtain ⟨δ, hδ_pos, hw_good⟩ := exists_good_perturbation hn z hz
  have hcont_rhs : ContinuousAt (fun u : Fin n → ℂ =>
      (∏ j : Fin n, u j) ^ m *
        (evalH u Finset.univ m * evalH (fun j => (u j)⁻¹) Finset.univ m -
          evalH u Finset.univ (m - 1) * evalH (fun j => (u j)⁻¹) Finset.univ (m - 1))) z := by
    have hP : ContinuousAt (fun u : Fin n → ℂ => (∏ j : Fin n, u j) ^ m) z :=
      ((continuous_finsetProd _ fun j _ => continuous_apply j).pow m).continuousAt
    have h1 : ContinuousAt (fun u : Fin n → ℂ => evalH u Finset.univ m) z :=
      (continuous_evalH m).continuousAt
    have h2 : ContinuousAt (fun u : Fin n → ℂ => evalH (fun j => (u j)⁻¹) Finset.univ m) z :=
      continuousAt_evalH_inv m hz
    have h3 : ContinuousAt (fun u : Fin n → ℂ => evalH u Finset.univ (m - 1)) z :=
      (continuous_evalH (m - 1)).continuousAt
    have h4 : ContinuousAt (fun u : Fin n → ℂ => evalH (fun j => (u j)⁻¹) Finset.univ (m - 1)) z :=
      continuousAt_evalH_inv (m - 1) hz
    exact hP.mul ((h1.mul h2).sub (h3.mul h4))
  have hseq_tendsto : Tendsto (fun k : ℕ => w (δ / (k + 2 : ℝ))) atTop (nhds z) := by
    have ht : Tendsto (fun k : ℕ => δ / (k + 2 : ℝ)) atTop (nhds 0) := by
      have h1 : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop h1
    change Tendsto (w ∘ fun k : ℕ => δ / (k + 2 : ℝ)) atTop (nhds z)
    simpa [hw0] using hw_cont.continuousAt.tendsto.comp ht
  have hlhs_t : Tendsto (fun k : ℕ => schurValue m (w (δ / (k + 2 : ℝ)))) atTop
      (nhds (schurValue m z)) :=
    (continuous_schurValue m).continuousAt.tendsto.comp hseq_tendsto
  have hrhs_t : Tendsto (fun k : ℕ =>
      (∏ j : Fin n, w (δ / (k + 2 : ℝ)) j) ^ m *
        (evalH (w (δ / (k + 2 : ℝ))) Finset.univ m *
            evalH (fun j => (w (δ / (k + 2 : ℝ)) j)⁻¹) Finset.univ m -
          evalH (w (δ / (k + 2 : ℝ))) Finset.univ (m - 1) *
            evalH (fun j => (w (δ / (k + 2 : ℝ)) j)⁻¹) Finset.univ (m - 1))) atTop
      (nhds ((∏ j : Fin n, z j) ^ m *
        (evalH z Finset.univ m * evalH (fun j => (z j)⁻¹) Finset.univ m -
          evalH z Finset.univ (m - 1) * evalH (fun j => (z j)⁻¹) Finset.univ (m - 1)))) :=
    hcont_rhs.tendsto.comp hseq_tendsto
  have heq_seq : ∀ k : ℕ,
      schurValue m (w (δ / (k + 2 : ℝ))) =
        (∏ j : Fin n, w (δ / (k + 2 : ℝ)) j) ^ m *
          (evalH (w (δ / (k + 2 : ℝ))) Finset.univ m *
              evalH (fun j => (w (δ / (k + 2 : ℝ)) j)⁻¹) Finset.univ m -
            evalH (w (δ / (k + 2 : ℝ))) Finset.univ (m - 1) *
              evalH (fun j => (w (δ / (k + 2 : ℝ)) j)⁻¹) Finset.univ (m - 1)) := by
    intro k
    have ht0 : 0 < δ / ((k : ℝ) + 2) := div_pos hδ_pos (by positivity)
    have htδ : δ / ((k : ℝ) + 2) < δ :=
      div_lt_self hδ_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
    obtain ⟨hnz, hinj⟩ := hw_good _ ht0 htδ
    exact hinj_case _ hnz hinj
  refine tendsto_nhds_unique hlhs_t ?_
  simpa only [heq_seq] using hrhs_t

/-- On the unit torus, `evalH (z⁻¹) = star (evalH z)` and `‖schurValue m z‖ ≤ ‖h_m‖² + ‖h_{m-1}‖²`. -/
private lemma norm_schurValue_le {n : ℕ} (hn : 2 ≤ n) (m : ℕ) (hm : 1 ≤ m)
    (z : Fin n → ℂ) (hz : ∀ j, ‖z j‖ = 1) :
    ‖schurValue m z‖ ≤
      ‖evalH z Finset.univ m‖ ^ 2 + ‖evalH z Finset.univ (m - 1)‖ ^ 2 := by
  have hnz : ∀ j, z j ≠ 0 := fun j => norm_pos_iff.mp (by rw [hz j]; norm_num)
  have hinv_conj : (fun j => (z j)⁻¹) = (fun j => starRingEnd ℂ (z j)) := by
    ext j
    have hmul : z j * starRingEnd ℂ (z j) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz j]
      simp
    exact inv_eq_of_mul_eq_one_right hmul
  have hstar_evalH : ∀ k : ℕ,
      evalH (fun j => (z j)⁻¹) Finset.univ k = starRingEnd ℂ (evalH z Finset.univ k) := by
    intro k
    rw [hinv_conj]
    unfold evalH
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_multiset_prod, Multiset.map_map]
    rfl
  rw [schurValue_eq_evalH hn m hm z hnz, norm_mul, norm_pow]
  have hPnorm : ‖∏ j : Fin n, z j‖ = 1 := by
    rw [norm_prod]
    apply Finset.prod_eq_one
    intro j _
    exact hz j
  rw [hPnorm, one_pow, one_mul, hstar_evalH m, hstar_evalH (m - 1)]
  calc ‖evalH z Finset.univ m * starRingEnd ℂ (evalH z Finset.univ m) -
          evalH z Finset.univ (m - 1) * starRingEnd ℂ (evalH z Finset.univ (m - 1))‖
      ≤ ‖evalH z Finset.univ m * starRingEnd ℂ (evalH z Finset.univ m)‖ +
        ‖evalH z Finset.univ (m - 1) * starRingEnd ℂ (evalH z Finset.univ (m - 1))‖ :=
          norm_sub_le _ _
    _ = ‖evalH z Finset.univ m‖ ^ 2 + ‖evalH z Finset.univ (m - 1)‖ ^ 2 := by
          simp only [norm_mul, RCLike.norm_conj, sq]

/-! ## Piece 2: Generating function and discrete Fourier bound for `‖evalH‖` -/

private lemma evalH_insert_eq_range {n : ℕ} (z : Fin n → ℂ) {S : Finset (Fin n)} {a : Fin n}
    (ha : a ∉ S) (k : ℕ) :
    evalH z (insert a S) k =
      ∑ i ∈ Finset.range (k + 1), (z a) ^ i * evalH z S (k - i) := by
  induction k with
  | zero => simp [evalH_zero]
  | succ k ih =>
    rw [evalH_insert_succ z ha k, ih, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.add_sub_add_right, pow_succ']
    ring

private lemma hasSum_evalH {n : ℕ} (z : Fin n → ℂ) (hz : ∀ j, ‖z j‖ = 1) (S : Finset (Fin n))
    {w : ℂ} (hw : ‖w‖ < 1) :
    Summable (fun k : ℕ => ‖evalH z S k * w ^ k‖) ∧
      HasSum (fun k : ℕ => evalH z S k * w ^ k) (∏ j ∈ S, (1 - z j * w)⁻¹) := by
  induction S using Finset.induction_on with
  | empty =>
    have hfn : ∀ k : ℕ, evalH z ∅ k * w ^ k = if k = 0 then (1 : ℂ) else 0 := fun k => by
      cases k <;> simp [evalH_empty]
    simp_rw [hfn]
    rw [Finset.prod_empty]
    constructor
    · refine summable_of_ne_finset_zero (s := {0}) ?_
      intro k hk
      simp only [Finset.mem_singleton] at hk
      simp [hk]
    · exact hasSum_ite_eq 0 (1 : ℂ)
  | insert a S ha ih =>
    obtain ⟨hS_norm, hS_sum⟩ := ih
    have hzw : ‖z a * w‖ < 1 := by rw [norm_mul, hz a, one_mul]; exact hw
    let f : ℕ → ℂ := fun k => (z a * w) ^ k
    let g : ℕ → ℂ := fun k => evalH z S k * w ^ k
    have hf_norm : Summable (fun k : ℕ => ‖f k‖) := by
      dsimp only [f]
      simp_rw [norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg _) hzw
    have hf_sum : HasSum f (1 - z a * w)⁻¹ :=
      hasSum_geometric_of_norm_lt_one hzw
    have hrange_eq : ∀ k : ℕ,
        evalH z (insert a S) k * w ^ k =
          ∑ i ∈ Finset.range (k + 1), f i * g (k - i) := by
      intro k
      rw [evalH_insert_eq_range z ha k, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hadd : i + (k - i) = k := Nat.add_sub_of_le hik
      dsimp only [f, g]
      calc (z a) ^ i * evalH z S (k - i) * w ^ k
          = (z a) ^ i * evalH z S (k - i) * w ^ (i + (k - i)) := by rw [hadd]
        _ = (z a * w) ^ i * (evalH z S (k - i) * w ^ (k - i)) := by rw [pow_add, mul_pow]; ring
    simp_rw [hrange_eq]
    constructor
    · exact summable_norm_sum_mul_range_of_summable_norm (f := f) (g := g) hf_norm hS_norm
    · rw [Finset.prod_insert ha, ← hf_sum.tsum_eq, ← hS_sum.tsum_eq]
      exact hasSum_sum_range_mul_of_summable_norm (f := f) (g := g) hf_norm hS_norm

/-- Orthogonality of `M`-th roots of unity. -/
private lemma root_of_unity_orth {M : ℕ} (hMpos : 0 < M) (d : ℤ) :
    let ω : Fin M → ℂ := fun ℓ =>
      Complex.exp (((2 * Real.pi * (ℓ.val : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I)
    (1 / (M : ℂ)) * ∑ ℓ : Fin M, (ω ℓ) ^ d =
      if ((M : ℤ) ∣ d) then 1 else 0 := by
  intro ω
  let ζ : ℂ := Complex.exp (((2 * Real.pi * (d : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I)
  have hpow_ℓ : ∀ ℓ : Fin M, (ω ℓ) ^ d = ζ ^ ℓ.val := by
    intro ℓ
    dsimp [ω, ζ]
    rw [← Complex.exp_int_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  simp_rw [hpow_ℓ]
  rw [Fin.sum_univ_eq_sum_range (fun ℓ => ζ ^ ℓ) M]
  have hMC : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hMpos.ne'
  by_cases hd : (M : ℤ) ∣ d
  · obtain ⟨q, hq⟩ := hd
    have hζ1 : ζ = 1 := by
      dsimp [ζ]
      have hqC : (d : ℂ) = (M : ℂ) * (q : ℂ) := by exact_mod_cast hq
      have harg : (((2 * Real.pi * (d : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) =
          (q : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        push_cast
        rw [hqC]
        field_simp [hMC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [if_pos ⟨q, hq⟩, hζ1]
    simp [hMC]
  · rw [if_neg hd]
    have hζne : ζ ≠ 1 := by
      intro hζ1
      rw [Complex.exp_eq_one_iff] at hζ1
      obtain ⟨q, hq⟩ := hζ1
      apply hd
      refine ⟨q, ?_⟩
      have h2piI : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hq' : ((d : ℂ) / (M : ℂ)) * (2 * ↑Real.pi * Complex.I) =
          (q : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        convert hq using 1
        push_cast
        ring
      have hdq : (d : ℂ) / (M : ℂ) = (q : ℂ) := mul_right_cancel₀ h2piI hq'
      have hdq' : (d : ℂ) = (M : ℂ) * (q : ℂ) := by
        rw [← hdq]; field_simp [hMC]
      exact_mod_cast hdq'
    have hζM : ζ ^ M = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have harg : (M : ℂ) * (((2 * Real.pi * (d : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I) =
          (d : ℂ) * (2 * ↑Real.pi * Complex.I) := by
        push_cast
        field_simp [hMC]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [geom_sum_eq hζne, hζM, sub_self, zero_div, mul_zero]

/-- Fixed-`M` discrete Fourier bound with tail error. -/
private lemma norm_evalH_tail_bound {n : ℕ} (z : Fin n → ℂ) (hz : ∀ j, ‖z j‖ = 1)
    (m : ℕ) {R B : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hB : ∀ θ : ℝ, ∏ j : Fin n, ‖1 - z j * (R : ℂ) * Complex.exp (Complex.I * θ)‖⁻¹ ≤ B)
    (hnorm_summable : Summable (fun k : ℕ => ‖evalH z Finset.univ k‖ * R ^ k))
    {M : ℕ} (hM : m < M) :
    ‖evalH z Finset.univ m‖ * R ^ m ≤
      B + ∑' k : ℕ, if M ≤ k then ‖evalH z Finset.univ k‖ * R ^ k else 0 := by
  have hMpos : 0 < M := by omega
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  let ω : Fin M → ℂ := fun ℓ =>
    Complex.exp (((2 * Real.pi * (ℓ.val : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I)
  have hω_norm : ∀ ℓ : Fin M, ‖ω ℓ‖ = 1 := fun ℓ =>
    Complex.norm_exp_ofReal_mul_I _
  have hℓ_sum : ∀ ℓ : Fin M,
      HasSum (fun k : ℕ => evalH z Finset.univ k * (R : ℂ) ^ k * (ω ℓ) ^ ((k : ℤ) - (m : ℤ)))
        ((ω ℓ) ^ (-(m : ℤ)) * ∏ j : Fin n, (1 - z j * ((R : ℂ) * ω ℓ))⁻¹) := by
    intro ℓ
    have hw : ‖(R : ℂ) * ω ℓ‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le, hω_norm ℓ, mul_one]; exact hR1
    have hs := (hasSum_evalH z hz Finset.univ hw).2.mul_left ((ω ℓ) ^ (-(m : ℤ)))
    refine hs.congr_fun fun k => ?_
    have hne : ω ℓ ≠ 0 := Complex.exp_ne_zero _
    rw [mul_pow, zpow_sub₀ hne, zpow_natCast, zpow_neg, zpow_natCast]
    ring
  have havg_sum :
      HasSum (fun k : ℕ =>
          evalH z Finset.univ k * (R : ℂ) ^ k *
            ((1 / (M : ℂ)) * ∑ ℓ : Fin M, (ω ℓ) ^ ((k : ℤ) - (m : ℤ))))
        ((1 / (M : ℂ)) * ∑ ℓ : Fin M,
          ((ω ℓ) ^ (-(m : ℤ)) * ∏ j : Fin n, (1 - z j * ((R : ℂ) * ω ℓ))⁻¹)) := by
    have hs := (hasSum_sum (fun ℓ (_ : ℓ ∈ Finset.univ) => hℓ_sum ℓ)).mul_left (1 / (M : ℂ))
    refine hs.congr_fun fun k => ?_
    rw [← Finset.mul_sum]
    ring
  have horth : ∀ k : ℕ,
      (1 / (M : ℂ)) * ∑ ℓ : Fin M, (ω ℓ) ^ ((k : ℤ) - (m : ℤ)) =
        if ((M : ℤ) ∣ ((k : ℤ) - (m : ℤ))) then 1 else 0 := fun k =>
    root_of_unity_orth hMpos ((k : ℤ) - (m : ℤ))
  have havg_norm :
      ‖(1 / (M : ℂ)) * ∑ ℓ : Fin M,
        ((ω ℓ) ^ (-(m : ℤ)) * ∏ j : Fin n, (1 - z j * ((R : ℂ) * ω ℓ))⁻¹)‖ ≤ B := by
    rw [norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have hsum_le :
        ‖∑ ℓ : Fin M, ((ω ℓ) ^ (-(m : ℤ)) * ∏ j : Fin n, (1 - z j * ((R : ℂ) * ω ℓ))⁻¹)‖ ≤
          (M : ℝ) * B := by
      calc ‖∑ ℓ : Fin M, ((ω ℓ) ^ (-(m : ℤ)) * ∏ j : Fin n, (1 - z j * ((R : ℂ) * ω ℓ))⁻¹)‖
          ≤ ∑ ℓ : Fin M, ‖(ω ℓ) ^ (-(m : ℤ)) * ∏ j : Fin n, (1 - z j * ((R : ℂ) * ω ℓ))⁻¹‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _ℓ : Fin M, B := by
            refine Finset.sum_le_sum fun ℓ _ => ?_
            rw [norm_mul, norm_zpow, hω_norm ℓ, one_zpow, one_mul, norm_prod]
            have hprod :
                ∏ j : Fin n, ‖(1 - z j * ((R : ℂ) * ω ℓ))⁻¹‖ =
                  ∏ j : Fin n, ‖1 - z j * (R : ℂ) *
                    Complex.exp (Complex.I * ((2 * Real.pi * (ℓ.val : ℝ) / (M : ℝ) : ℝ) : ℂ))‖⁻¹ := by
              refine Finset.prod_congr rfl fun j _ => ?_
              rw [norm_inv]
              congr 1
              dsimp [ω]
              rw [mul_comm Complex.I, ← mul_assoc]
            rw [hprod]
            exact hB (2 * Real.pi * (ℓ.val : ℝ) / (M : ℝ))
        _ = (M : ℝ) * B := by simp
    calc 1 / (M : ℝ) *
          ‖∑ ℓ : Fin M, ((ω ℓ) ^ (-(m : ℤ)) * ∏ j : Fin n, (1 - z j * ((R : ℂ) * ω ℓ))⁻¹)‖
        ≤ 1 / (M : ℝ) * ((M : ℝ) * B) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = B := by field_simp [hMR.ne']
  let g : ℕ → ℂ := fun k =>
    evalH z Finset.univ k * (R : ℂ) ^ k *
      ((1 / (M : ℂ)) * ∑ ℓ : Fin M, (ω ℓ) ^ ((k : ℤ) - (m : ℤ)))
  have hg_norm_le : ∀ k : ℕ, ‖g k‖ ≤ ‖evalH z Finset.univ k‖ * R ^ k := by
    intro k
    dsimp only [g]
    rw [horth k]
    split_ifs
    · rw [mul_one, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR0.le]
    · simp; positivity
  have hsplit_sum := Summable.sum_add_tsum_nat_add M havg_sum.summable
  have hhead : ∑ k ∈ Finset.range M, g k = evalH z Finset.univ m * (R : ℂ) ^ m := by
    rw [Finset.sum_eq_single m]
    · dsimp only [g]
      rw [horth m]
      simp
    · intro k hk hkm
      have hkM : k < M := Finset.mem_range.mp hk
      dsimp only [g]
      rw [horth k]
      have hndvd : ¬ ((M : ℤ) ∣ ((k : ℤ) - (m : ℤ))) := by
        intro ⟨q, hq⟩
        have hq0 : q ≠ 0 := by
          intro h; subst h; simp at hq; omega
        rcases Int.lt_or_gt_of_ne hq0 with hqneg | hqpos
        · have : (M : ℤ) * q ≤ -(M : ℤ) := by nlinarith
          omega
        · have : (M : ℤ) ≤ (M : ℤ) * q := by nlinarith
          omega
      simp [hndvd]
    · intro hm_not
      exact (hm_not (Finset.mem_range.mpr hM)).elim
  have hs_shift : Summable (fun k : ℕ => ‖evalH z Finset.univ (k + M)‖ * R ^ (k + M)) :=
    hnorm_summable.comp_injective (add_left_injective M)
  have hs_gshift : Summable (fun k : ℕ => ‖g (k + M)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hg_norm_le (k + M)) hs_shift
  have htail_eq :
      ∑' k : ℕ, ‖g (k + M)‖ ≤
        ∑' k : ℕ, if M ≤ k then ‖evalH z Finset.univ k‖ * R ^ k else 0 := by
    have hshift :
        (∑' k : ℕ, if M ≤ k then ‖evalH z Finset.univ k‖ * R ^ k else 0) =
          ∑' k : ℕ, ‖evalH z Finset.univ (k + M)‖ * R ^ (k + M) := by
      have hsub : Summable (fun k : ℕ => if M ≤ k then ‖evalH z Finset.univ k‖ * R ^ k else 0) :=
        Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
          (fun k => by split_ifs; exact le_rfl; positivity) hnorm_summable
      have hs := Summable.sum_add_tsum_nat_add M hsub
      have h0 : ∑ k ∈ Finset.range M,
          (if M ≤ k then ‖evalH z Finset.univ k‖ * R ^ k else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have : ¬ M ≤ k := by have := Finset.mem_range.mp hk; omega
        simp [this]
      rw [h0, zero_add] at hs
      rw [← hs]
      refine tsum_congr fun k => by simp
    rw [hshift]
    exact hs_gshift.tsum_le_tsum (fun k => hg_norm_le (k + M)) hs_shift
  have htail_norm : ‖∑' k : ℕ, g (k + M)‖ ≤ ∑' k : ℕ, ‖g (k + M)‖ :=
    norm_tsum_le_tsum_norm hs_gshift
  have htri : ‖evalH z Finset.univ m * (R : ℂ) ^ m‖ ≤ ‖∑' k : ℕ, g k‖ + ‖∑' k : ℕ, g (k + M)‖ := by
    have : evalH z Finset.univ m * (R : ℂ) ^ m = (∑' k : ℕ, g k) - ∑' k : ℕ, g (k + M) := by
      rw [← hhead]
      exact eq_sub_of_add_eq hsplit_sum
    rw [this]
    exact norm_sub_le _ _
  have hnorm_lhs : ‖evalH z Finset.univ m * (R : ℂ) ^ m‖ = ‖evalH z Finset.univ m‖ * R ^ m := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR0.le]
  rw [hnorm_lhs, havg_sum.tsum_eq] at htri
  linarith [htri, havg_norm, htail_norm, htail_eq]

/-- Discrete root-of-unity extraction: `‖evalH z univ m‖ ≤ R⁻¹^m * B` whenever
`∏ j, ‖1 - z j * R * exp(I * θ)‖⁻¹ ≤ B` for all `θ : ℝ`. -/
private lemma norm_evalH_le_of_circle_bound {n : ℕ} (z : Fin n → ℂ) (hz : ∀ j, ‖z j‖ = 1)
    (m : ℕ) {R B : ℝ} (hR0 : 0 < R) (hR1 : R < 1) (_hB0 : 0 ≤ B)
    (hB : ∀ θ : ℝ, ∏ j : Fin n, ‖1 - z j * (R : ℂ) * Complex.exp (Complex.I * θ)‖⁻¹ ≤ B) :
    ‖evalH z Finset.univ m‖ ≤ R⁻¹ ^ m * B := by
  have hRnorm : ‖(R : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hR0.le]; exact hR1
  have hnorm_summable : Summable (fun k : ℕ => ‖evalH z Finset.univ k‖ * R ^ k) := by
    have hs := (hasSum_evalH z hz Finset.univ hRnorm).1
    refine hs.congr fun k => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR0.le]
  suffices hmain : ‖evalH z Finset.univ m‖ * R ^ m ≤ B by
    calc ‖evalH z Finset.univ m‖
        = (‖evalH z Finset.univ m‖ * R ^ m) * R⁻¹ ^ m := by
            rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hR0.ne', one_pow, mul_one]
      _ ≤ B * R⁻¹ ^ m := mul_le_mul_of_nonneg_right hmain (by positivity)
      _ = R⁻¹ ^ m * B := mul_comm _ _
  have htail_tendsto :
      Tendsto (fun M : ℕ => ∑' k : ℕ, if M ≤ k then ‖evalH z Finset.univ k‖ * R ^ k else 0)
        atTop (nhds 0) := by
    have h1 := hnorm_summable.hasSum.tendsto_sum_nat
    have h2 : ∀ M : ℕ,
        (∑' k : ℕ, if M ≤ k then ‖evalH z Finset.univ k‖ * R ^ k else 0) =
          (∑' k : ℕ, ‖evalH z Finset.univ k‖ * R ^ k) -
            ∑ k ∈ Finset.range M, ‖evalH z Finset.univ k‖ * R ^ k := by
      intro M
      have hs := Summable.sum_add_tsum_nat_add M hnorm_summable
      have hsub : Summable (fun k : ℕ => if M ≤ k then ‖evalH z Finset.univ k‖ * R ^ k else 0) :=
        Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity)
          (fun k => by split_ifs; exact le_rfl; positivity) hnorm_summable
      have hs' := Summable.sum_add_tsum_nat_add M hsub
      have h0 : ∑ k ∈ Finset.range M,
          (if M ≤ k then ‖evalH z Finset.univ k‖ * R ^ k else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        have : ¬ M ≤ k := by have := Finset.mem_range.mp hk; omega
        simp [this]
      rw [h0, zero_add] at hs'
      have hcongr :
          (∑' k : ℕ, if M ≤ k + M then ‖evalH z Finset.univ (k + M)‖ * R ^ (k + M) else 0) =
            ∑' k : ℕ, ‖evalH z Finset.univ (k + M)‖ * R ^ (k + M) := by
        refine tsum_congr fun k => by simp
      rw [hcongr] at hs'
      linarith
    simp_rw [h2]
    simpa using (tendsto_const_nhds (x := ∑' k : ℕ, ‖evalH z Finset.univ k‖ * R ^ k)).sub h1
  have hle_t : Tendsto (fun M : ℕ =>
      B + ∑' k : ℕ, if M ≤ k then ‖evalH z Finset.univ k‖ * R ^ k else 0) atTop (nhds B) := by
    simpa using tendsto_const_nhds.add htail_tendsto
  exact ge_of_tendsto hle_t (eventually_atTop.mpr ⟨m + 1, fun M hM =>
    norm_evalH_tail_bound z hz m hR0 hR1 hB hnorm_summable (M := M) (by omega)⟩)

/-! ## Piece 3: Fejér kernel concentration bound (`K = 3`) -/

private lemma fejer_expand (u : ℂ) (hu : ‖u‖ = 1) :
    ‖(1 : ℂ) + u + u ^ 2 + u ^ 3‖ ^ 2 =
      4 + 6 * u.re + 4 * (u ^ 2).re + 2 * (u ^ 3).re := by
  have hmul : u * starRingEnd ℂ u = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; simp
  have h11 : u * starRingEnd ℂ u = 1 := hmul
  have h22 : u ^ 2 * (starRingEnd ℂ u) ^ 2 = 1 := by rw [← mul_pow, hmul, one_pow]
  have h33 : u ^ 3 * (starRingEnd ℂ u) ^ 3 = 1 := by rw [← mul_pow, hmul, one_pow]
  have hnorm_sq : ((‖(1 : ℂ) + u + u ^ 2 + u ^ 3‖ ^ 2 : ℝ) : ℂ) =
      ((1 : ℂ) + u + u ^ 2 + u ^ 3) * starRingEnd ℂ ((1 : ℂ) + u + u ^ 2 + u ^ 3) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hre : ∀ w : ℂ, (w + starRingEnd ℂ w) = 2 * (w.re : ℂ) := fun w => by
    rw [Complex.add_conj]; push_cast; ring
  have hC : ((‖(1 : ℂ) + u + u ^ 2 + u ^ 3‖ ^ 2 : ℝ) : ℂ) =
      ((4 + 6 * u.re + 4 * (u ^ 2).re + 2 * (u ^ 3).re : ℝ) : ℂ) := by
    rw [hnorm_sq]
    simp only [map_add, map_one, map_pow]
    have h1 := hre u
    have h2 := hre (u ^ 2)
    have h3 := hre (u ^ 3)
    rw [map_pow] at h2 h3
    push_cast
    linear_combination
      h11 + h22 + h33 +
      (u + starRingEnd ℂ u) * h11 +
      (u + starRingEnd ℂ u) * h22 +
      (u ^ 2 + (starRingEnd ℂ u) ^ 2) * h11 +
      3 * h1 + 2 * h2 + h3
  exact_mod_cast hC

private lemma fejer_lower_close (u : ℂ) (hu : ‖u‖ = 1) (hclose : ‖1 - u‖ ≤ 1 / 6) :
    (9 : ℝ) ≤ ‖(1 : ℂ) + u + u ^ 2 + u ^ 3‖ ^ 2 := by
  have h1 : ‖u - 1‖ ≤ 1 / 6 := by rw [norm_sub_rev]; exact hclose
  have h2 : ‖u ^ 2 - 1‖ ≤ 2 / 6 := by
    have : u ^ 2 - 1 = (u - 1) * (u + 1) := by ring
    rw [this, norm_mul]
    have hadd : ‖u + 1‖ ≤ 2 := by
      calc ‖u + 1‖ ≤ ‖u‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ = 2 := by rw [hu, norm_one]; norm_num
    nlinarith [norm_nonneg (u - 1)]
  have h3 : ‖u ^ 3 - 1‖ ≤ 3 / 6 := by
    have : u ^ 3 - 1 = (u - 1) * (u ^ 2 + u + 1) := by ring
    rw [this, norm_mul]
    have hadd : ‖u ^ 2 + u + 1‖ ≤ 3 := by
      calc ‖u ^ 2 + u + 1‖ ≤ ‖u ^ 2 + u‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ ‖u ^ 2‖ + ‖u‖ + ‖(1 : ℂ)‖ := by linarith [norm_add_le (u ^ 2) u]
        _ = 3 := by rw [norm_pow, hu, norm_one]; norm_num
    nlinarith [norm_nonneg (u - 1)]
  have hdiff : ‖((1 : ℂ) + u + u ^ 2 + u ^ 3) - 4‖ ≤ 1 := by
    have : ((1 : ℂ) + u + u ^ 2 + u ^ 3) - 4 = (u - 1) + (u ^ 2 - 1) + (u ^ 3 - 1) := by ring
    rw [this]
    calc ‖(u - 1) + (u ^ 2 - 1) + (u ^ 3 - 1)‖
        ≤ ‖(u - 1) + (u ^ 2 - 1)‖ + ‖u ^ 3 - 1‖ := norm_add_le _ _
      _ ≤ ‖u - 1‖ + ‖u ^ 2 - 1‖ + ‖u ^ 3 - 1‖ := by linarith [norm_add_le (u - 1) (u ^ 2 - 1)]
      _ ≤ 1 / 6 + 2 / 6 + 3 / 6 := by linarith
      _ = 1 := by norm_num
  have hge3 : (3 : ℝ) ≤ ‖(1 : ℂ) + u + u ^ 2 + u ^ 3‖ := by
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    have hrev := norm_sub_norm_le (4 : ℂ) ((1 : ℂ) + u + u ^ 2 + u ^ 3)
    rw [norm_sub_rev] at hrev
    linarith
  nlinarith

private lemma close_count_bound {n : ℕ} (z : Fin n → ℂ) (hz : ∀ j, ‖z j‖ = 1)
    {C : ℝ} (_hC : 0 < C)
    (hpow : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ‖∑ j : Fin n, z j ^ k‖ ≤ C * Real.log (n : ℝ))
    (θ : ℝ) :
    let u : Fin n → ℂ := fun j => z j * Complex.exp (Complex.I * θ)
    ((Finset.univ.filter (fun j : Fin n => ‖1 - u j‖ ≤ 1 / 6)).card : ℝ) ≤
      (4 / 9 : ℝ) * ((n : ℝ) + 3 * C * Real.log (n : ℝ)) := by
  intro u
  have hexp_norm : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
  have hu : ∀ j, ‖u j‖ = 1 := fun j => by
    dsimp [u]; rw [norm_mul, hz j, hexp_norm, mul_one]
  have hpow_u : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ‖∑ j : Fin n, u j ^ k‖ ≤ C * Real.log (n : ℝ) := by
    intro k hk1 hk3
    have hsum : ∑ j : Fin n, u j ^ k =
        Complex.exp (Complex.I * (θ : ℂ)) ^ k * ∑ j : Fin n, z j ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [u]; rw [mul_pow]; ring
    rw [hsum, norm_mul, norm_pow, hexp_norm, one_pow, one_mul]
    exact hpow k hk1 hk3
  have hsum_fejer :
      ∑ j : Fin n, ‖(1 : ℂ) + u j + u j ^ 2 + u j ^ 3‖ ^ 2 ≤
        4 * (n : ℝ) + 12 * C * Real.log (n : ℝ) := by
    have hexp :
        ∑ j : Fin n, ‖(1 : ℂ) + u j + u j ^ 2 + u j ^ 3‖ ^ 2 =
          4 * (n : ℝ) + 6 * (∑ j : Fin n, u j).re +
            4 * (∑ j : Fin n, u j ^ 2).re + 2 * (∑ j : Fin n, u j ^ 3).re := by
      simp_rw [fejer_expand (u _) (hu _)]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.mul_sum, Complex.re_sum]
      ring
    rw [hexp]
    have h1 : (∑ j : Fin n, u j).re ≤ C * Real.log (n : ℝ) := by
      calc (∑ j : Fin n, u j).re ≤ ‖∑ j : Fin n, u j‖ := Complex.re_le_norm _
        _ = ‖∑ j : Fin n, u j ^ 1‖ := by simp
        _ ≤ C * Real.log (n : ℝ) := hpow_u 1 le_rfl (by omega)
    have h2 : (∑ j : Fin n, u j ^ 2).re ≤ C * Real.log (n : ℝ) :=
      (Complex.re_le_norm _).trans (hpow_u 2 (by omega) (by omega))
    have h3 : (∑ j : Fin n, u j ^ 3).re ≤ C * Real.log (n : ℝ) :=
      (Complex.re_le_norm _).trans (hpow_u 3 (by omega) le_rfl)
    linarith
  let Sclose := Finset.univ.filter (fun j : Fin n => ‖1 - u j‖ ≤ 1 / 6)
  have hlower : (9 : ℝ) * (Sclose.card : ℝ) ≤
      ∑ j : Fin n, ‖(1 : ℂ) + u j + u j ^ 2 + u j ^ 3‖ ^ 2 := by
    calc (9 : ℝ) * (Sclose.card : ℝ)
        = ∑ _j ∈ Sclose, (9 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ j ∈ Sclose, ‖(1 : ℂ) + u j + u j ^ 2 + u j ^ 3‖ ^ 2 := by
          refine Finset.sum_le_sum fun j hj => ?_
          exact fejer_lower_close (u j) (hu j) (Finset.mem_filter.mp hj).2
      _ ≤ ∑ j : Fin n, ‖(1 : ℂ) + u j + u j ^ 2 + u j ^ 3‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _)
  linarith

private lemma circle_prod_bound {n : ℕ} (hn : 12 ≤ n) (z : Fin n → ℂ) (hz : ∀ j, ‖z j‖ = 1)
    {C : ℝ} (hC : 0 < C)
    (hpow : ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ‖∑ j : Fin n, z j ^ k‖ ≤ C * Real.log (n : ℝ))
    (θ : ℝ) :
    let R : ℝ := 1 - 1 / (n : ℝ)
    ∏ j : Fin n, ‖1 - z j * (R : ℂ) * Complex.exp (Complex.I * θ)‖⁻¹ ≤
      (n : ℝ) ^ ((4 / 9 : ℝ) * ((n : ℝ) + 3 * C * Real.log (n : ℝ))) * (12 : ℝ) ^ n := by
  intro R
  have hnR : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hR0 : 0 < R := by
    dsimp [R]
    have : 1 / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by linarith)
    linarith
  have hR_le : 1 - R = 1 / (n : ℝ) := by dsimp [R]; ring
  let u : Fin n → ℂ := fun j => z j * Complex.exp (Complex.I * θ)
  have hexp_norm : ‖Complex.exp (Complex.I * (θ : ℂ))‖ = 1 := by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I θ
  have hu : ∀ j, ‖u j‖ = 1 := fun j => by
    dsimp [u]; rw [norm_mul, hz j, hexp_norm, mul_one]
  let Sclose := Finset.univ.filter (fun j : Fin n => ‖1 - u j‖ ≤ 1 / 6)
  have hrew : ∀ j : Fin n,
      1 - z j * (R : ℂ) * Complex.exp (Complex.I * θ) = 1 - (R : ℂ) * u j := fun j => by
    dsimp [u]; ring
  simp_rw [hrew]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n => ‖1 - u j‖ ≤ 1 / 6)]
  have hclose_prod :
      ∏ j ∈ Sclose, ‖1 - (R : ℂ) * u j‖⁻¹ ≤ (n : ℝ) ^ Sclose.card := by
    calc ∏ j ∈ Sclose, ‖1 - (R : ℂ) * u j‖⁻¹
        ≤ ∏ _j ∈ Sclose, (n : ℝ) := by
          refine Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => ?_
          have hge : 1 / (n : ℝ) ≤ ‖1 - (R : ℂ) * u j‖ := by
            have h1 := norm_sub_norm_le (1 : ℂ) ((R : ℂ) * u j)
            rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR0.le, hu j, mul_one] at h1
            linarith [hR_le]
          calc ‖1 - (R : ℂ) * u j‖⁻¹ ≤ (1 / (n : ℝ))⁻¹ :=
                inv_anti₀ (by positivity) hge
            _ = (n : ℝ) := by simp
      _ = (n : ℝ) ^ Sclose.card := by simp
  have hfar_prod :
      ∏ j ∈ Finset.univ.filter (fun j : Fin n => ¬ ‖1 - u j‖ ≤ 1 / 6), ‖1 - (R : ℂ) * u j‖⁻¹ ≤
        (12 : ℝ) ^ n := by
    let Sfar := Finset.univ.filter (fun j : Fin n => ¬ ‖1 - u j‖ ≤ 1 / 6)
    calc ∏ j ∈ Sfar, ‖1 - (R : ℂ) * u j‖⁻¹
        ≤ ∏ _j ∈ Sfar, (12 : ℝ) := by
          refine Finset.prod_le_prod (fun _ _ => by positivity) fun j hj => ?_
          have hfar : 1 / 6 < ‖1 - u j‖ := not_le.mp (Finset.mem_filter.mp hj).2
          have hge : (1 / 12 : ℝ) ≤ ‖1 - (R : ℂ) * u j‖ := by
            have hdecomp : 1 - (R : ℂ) * u j = (1 - u j) + ((1 - R : ℝ) : ℂ) * u j := by
              push_cast; ring
            rw [hdecomp]
            have h1R_nn : 0 ≤ 1 - R := by rw [hR_le]; positivity
            have htri := norm_sub_norm_le (1 - u j) (-(((1 - R : ℝ) : ℂ) * u j))
            rw [sub_neg_eq_add, norm_neg, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg h1R_nn, hu j, mul_one] at htri
            have h1n : 1 / (n : ℝ) ≤ 1 / 12 := one_div_le_one_div_of_le (by norm_num) hnR
            linarith [hR_le]
          calc ‖1 - (R : ℂ) * u j‖⁻¹ ≤ (1 / 12 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hge
            _ = 12 := by norm_num
      _ = (12 : ℝ) ^ Sfar.card := by simp
      _ ≤ (12 : ℝ) ^ n := by
          refine pow_le_pow_right₀ (by norm_num) ?_
          calc Sfar.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
            _ = n := by simp
  have hcard_le : (Sclose.card : ℝ) ≤ (4 / 9 : ℝ) * ((n : ℝ) + 3 * C * Real.log (n : ℝ)) :=
    close_count_bound z hz hC hpow θ
  have hpow_le : (n : ℝ) ^ Sclose.card ≤
      (n : ℝ) ^ ((4 / 9 : ℝ) * ((n : ℝ) + 3 * C * Real.log (n : ℝ))) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hcard_le
  calc (∏ j ∈ Sclose, ‖1 - (R : ℂ) * u j‖⁻¹) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin n => ¬ ‖1 - u j‖ ≤ 1 / 6), ‖1 - (R : ℂ) * u j‖⁻¹)
      ≤ (n : ℝ) ^ Sclose.card * (12 : ℝ) ^ n :=
        mul_le_mul hclose_prod hfar_prod (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
    _ ≤ (n : ℝ) ^ ((4 / 9 : ℝ) * ((n : ℝ) + 3 * C * Real.log (n : ℝ))) * (12 : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right hpow_le (by positivity)

private lemma inv_R_pow_le_exp {n : ℕ} (hn : 12 ≤ n) (m : ℕ) (hm : m ≤ n ^ 2) :
    ((1 - 1 / (n : ℝ))⁻¹) ^ m ≤ Real.exp (2 * (n : ℝ)) := by
  have hnR : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hR_pos : (0 : ℝ) < 1 - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hinv_eq : (1 - 1 / (n : ℝ))⁻¹ = 1 + 1 / ((n : ℝ) - 1) := by
    field_simp [(by linarith : (n : ℝ) ≠ 0), (by linarith : (n : ℝ) - 1 ≠ 0)]
    ring
  rw [hinv_eq]
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  have h1 : 1 + 1 / ((n : ℝ) - 1) ≤ Real.exp (1 / ((n : ℝ) - 1)) := by
    linarith [Real.add_one_le_exp (1 / ((n : ℝ) - 1))]
  have h2 : (1 + 1 / ((n : ℝ) - 1)) ^ m ≤ (Real.exp (1 / ((n : ℝ) - 1))) ^ m :=
    pow_le_pow_left₀ (by positivity) h1 m
  rw [← Real.exp_nat_mul] at h2
  refine h2.trans (Real.exp_le_exp.mpr ?_)
  have hmR : (m : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hm
  have hdiv : (m : ℝ) * (1 / ((n : ℝ) - 1)) ≤ 2 * (n : ℝ) := by
    rw [mul_one_div, div_le_iff₀ (by linarith)]
    nlinarith
  exact hdiv

/-! ## Piece 4: Weyl dimension lower bound and final asymptotic comparison -/

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma prod_le_prod_subset_real {ι : Type*} [DecidableEq ι] {s t : Finset ι}
    (hst : s ⊆ t) (f : ι → ℝ) (hf : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  have h1 : 1 ≤ ∏ i ∈ t \ s, f i :=
    one_le_prod_real _ f (fun i hi => hf i (Finset.mem_sdiff.mp hi).1)
  have h2 : 0 ≤ ∏ i ∈ s, f i :=
    Finset.prod_nonneg (fun i hi => by linarith [hf i (hst hi)])
  nlinarith

private lemma weylDimension_ge {n : ℕ} (hn : 3 ≤ n) :
    ((n : ℝ) ^ (2 * (n - 2))) ≤ weylDimension n (n ^ 2) := by
  unfold weylDimension
  have hterm_ge_one : ∀ i j : Fin n, i < j →
      (1 : ℝ) ≤ 1 + ((rowLength (n ^ 2) i : ℝ) - (rowLength (n ^ 2) j : ℝ)) /
        ((j.val : ℝ) - (i.val : ℝ)) := by
    intro i j hij
    have hden : (0 : ℝ) < (j.val : ℝ) - (i.val : ℝ) := by
      have : i.val < j.val := hij
      have : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast this
      linarith
    have hnum : (0 : ℝ) ≤ (rowLength (n ^ 2) i : ℝ) - (rowLength (n ^ 2) j : ℝ) := by
      dsimp [rowLength]
      have hijv : i.val < j.val := hij
      have hjne0 : j.val ≠ 0 := by omega
      have hinen : i.val + 1 ≠ n := by omega
      simp only [hjne0, hinen, ↓reduceIte]
      split_ifs <;> push_cast <;> nlinarith
    linarith [div_nonneg hnum hden.le]
  let i0 : Fin n := ⟨0, by omega⟩
  let il : Fin n := ⟨n - 1, by omega⟩
  have hi0v : i0.val = 0 := rfl
  have hilv : il.val = n - 1 := rfl
  let mid : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => 0 < j.val ∧ j.val + 1 < n)
  have hmid_card : mid.card = n - 2 := by
    have hcompl : mid = (Finset.univ.erase i0).erase il := by
      ext j
      simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      constructor
      · intro ⟨h1, h2⟩
        refine ⟨?_, ?_⟩
        · intro h; have := congrArg Fin.val h; rw [hilv] at this; omega
        · intro h; have := congrArg Fin.val h; rw [hi0v] at this; omega
      · intro ⟨h1, h2⟩
        have hv1 : j.val ≠ n - 1 := fun h => h1 (Fin.ext (by rw [hilv]; exact h))
        have hv2 : j.val ≠ 0 := fun h => h2 (Fin.ext (by rw [hi0v]; exact h))
        omega
    rw [hcompl, Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, Fintype.card_fin]
    · omega
    · refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h; have := congrArg Fin.val h; rw [hi0v, hilv] at this; omega
  let rowProd : Fin n → ℝ := fun i =>
    ∏ j : Fin n with i < j,
      (1 + ((rowLength (n ^ 2) i : ℝ) - (rowLength (n ^ 2) j : ℝ)) /
        ((j.val : ℝ) - (i.val : ℝ)))
  have hrow_ge_one : ∀ i : Fin n, (1 : ℝ) ≤ rowProd i := fun i =>
    one_le_prod_real _ _ fun j hj => hterm_ge_one i j (Finset.mem_filter.mp hj).2
  -- Keep row `i0` and all rows `i ∈ mid`
  have hi0_not_mid : i0 ∉ mid := by simp [mid, i0]
  have houter : rowProd i0 * (∏ i ∈ mid, rowProd i) ≤ ∏ i : Fin n, rowProd i := by
    rw [← Finset.prod_insert hi0_not_mid]
    exact prod_le_prod_subset_real (Finset.subset_univ _) rowProd (fun i _ => hrow_ge_one i)
  -- In row `i0`, keep `j ∈ mid`: each factor is `1 + n² / j ≥ n`
  have hrow0 : (n : ℝ) ^ (n - 2) ≤ rowProd i0 := by
    have hsub : mid ⊆ Finset.univ.filter (fun j : Fin n => i0 < j) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, (Finset.mem_filter.mp hj).2.1⟩
    calc (n : ℝ) ^ (n - 2)
        = ∏ _j ∈ mid, (n : ℝ) := by rw [Finset.prod_const, hmid_card]
      _ ≤ ∏ j ∈ mid,
          (1 + ((rowLength (n ^ 2) i0 : ℝ) - (rowLength (n ^ 2) j : ℝ)) /
            ((j.val : ℝ) - (i0.val : ℝ))) := by
          refine Finset.prod_le_prod (fun _ _ => by positivity) fun j hj => ?_
          obtain ⟨hj0, hjn⟩ := (Finset.mem_filter.mp hj).2
          have hjne0 : j.val ≠ 0 := by omega
          have hjnen : j.val + 1 ≠ n := by omega
          simp only [rowLength, i0, ↓reduceIte, hjne0, hjnen, Nat.cast_zero, sub_zero]
          rw [show ((2 * n ^ 2 : ℕ) : ℝ) - ((n ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 by push_cast; ring]
          have hjpos : (0 : ℝ) < (j.val : ℝ) := by exact_mod_cast hj0
          have hjle : (j.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast j.isLt.le
          have hdiv : (n : ℝ) ≤ (n : ℝ) ^ 2 / (j.val : ℝ) := by
            rw [le_div_iff₀ hjpos]
            nlinarith
          linarith
      _ ≤ rowProd i0 :=
          prod_le_prod_subset_real hsub _
            (fun j hj => hterm_ge_one i0 j (Finset.mem_filter.mp hj).2)
  -- In each row `i ∈ mid`, keep `j = il`: factor is `1 + n² / (n - 1 - i) ≥ n`
  have hrowmid : (n : ℝ) ^ (n - 2) ≤ ∏ i ∈ mid, rowProd i := by
    calc (n : ℝ) ^ (n - 2)
        = ∏ _i ∈ mid, (n : ℝ) := by rw [Finset.prod_const, hmid_card]
      _ ≤ ∏ i ∈ mid, rowProd i := by
          refine Finset.prod_le_prod (fun _ _ => by positivity) fun i hi => ?_
          obtain ⟨hi0, hin⟩ := (Finset.mem_filter.mp hi).2
          have hil_mem : il ∈ Finset.univ.filter (fun j : Fin n => i < j) := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ il, ?_⟩
            change i.val < n - 1
            omega
          have hsing : (n : ℝ) ≤
              1 + ((rowLength (n ^ 2) i : ℝ) - (rowLength (n ^ 2) il : ℝ)) /
                ((il.val : ℝ) - (i.val : ℝ)) := by
            have hine0 : i.val ≠ 0 := by omega
            have hinen : i.val + 1 ≠ n := by omega
            have hlne0 : il.val ≠ 0 := by rw [hilv]; omega
            have hleqn : il.val + 1 = n := by rw [hilv]; omega
            simp only [rowLength, hine0, hinen, hlne0, hleqn, ↓reduceIte, Nat.cast_zero, sub_zero]
            have hden_pos : (0 : ℝ) < (il.val : ℝ) - (i.val : ℝ) := by
              have : i.val < il.val := by rw [hilv]; omega
              have : (i.val : ℝ) < (il.val : ℝ) := by exact_mod_cast this
              linarith
            have hden_le : (il.val : ℝ) - (i.val : ℝ) ≤ (n : ℝ) := by
              have h1 : (il.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast il.isLt.le
              linarith [Nat.cast_nonneg (α := ℝ) i.val]
            have hdiv : (n : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) / ((il.val : ℝ) - (i.val : ℝ)) := by
              rw [le_div_iff₀ hden_pos]
              push_cast
              nlinarith
            linarith
          calc (n : ℝ)
              ≤ ∏ j ∈ ({il} : Finset (Fin n)),
                  (1 + ((rowLength (n ^ 2) i : ℝ) - (rowLength (n ^ 2) j : ℝ)) /
                    ((j.val : ℝ) - (i.val : ℝ))) := by simpa using hsing
            _ ≤ rowProd i :=
                prod_le_prod_subset_real (Finset.singleton_subset_iff.mpr hil_mem) _
                  (fun j hj => hterm_ge_one i j (Finset.mem_filter.mp hj).2)
  have hmul : (n : ℝ) ^ (2 * (n - 2)) = (n : ℝ) ^ (n - 2) * (n : ℝ) ^ (n - 2) := by
    rw [two_mul, pow_add]
  rw [hmul]
  exact (mul_le_mul hrow0 hrowmid (by positivity) (by linarith [hrow_ge_one i0])).trans houter

/-- Elementary inequality `(Real.log x)^2 ≤ 4 * x` for `x ≥ 1`. -/
private lemma log_sq_le_four_mul {x : ℝ} (hx : 1 ≤ x) : Real.log x ^ 2 ≤ 4 * x := by
  have hsqrt : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
  have hlog : Real.log (Real.sqrt x) ≤ Real.sqrt x :=
    (Real.log_le_sub_one_of_pos hsqrt).trans (by linarith)
  have hlog2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt (by linarith)]
    ring
  have hnonneg : 0 ≤ Real.log x := Real.log_nonneg hx
  have hle : Real.log x ≤ 2 * Real.sqrt x := by linarith
  have hsq : Real.log x ^ 2 ≤ (2 * Real.sqrt x) ^ 2 :=
    pow_le_pow_left₀ hnonneg hle 2
  calc Real.log x ^ 2 ≤ (2 * Real.sqrt x) ^ 2 := hsq
    _ = 4 * Real.sqrt x ^ 2 := by ring
    _ = 4 * x := by rw [Real.sq_sqrt (by linarith)]

private lemma main_bound : type_of% @OMA.S_mo_244055.main := by
  refine ⟨3, by norm_num, 1 / 3, by norm_num, ?_⟩
  intro C hC
  -- Choose `N` large enough that `(1/9) * log N ≥ 12 + (32/3) * C` and `N ≥ 12`.
  let N : ℕ := max 12 (Nat.ceil (Real.exp (120 * (1 + C))))
  refine ⟨N, le_trans (by norm_num : 2 ≤ 12) (le_max_left _ _), ?_⟩
  intro n hn z hz hpow
  have hn12 : 12 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := by omega
  have hn3 : 3 ≤ n := by omega
  have hnR : (12 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn12
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_ge : 120 * (1 + C) ≤ Real.log (n : ℝ) := by
    have h1 : Real.exp (120 * (1 + C)) ≤ (n : ℝ) := by
      have hceil : Real.exp (120 * (1 + C)) ≤ (Nat.ceil (Real.exp (120 * (1 + C))) : ℝ) :=
        Nat.le_ceil _
      have hle : Nat.ceil (Real.exp (120 * (1 + C))) ≤ n := le_trans (le_max_right _ _) hn
      exact hceil.trans (by exact_mod_cast hle)
    calc 120 * (1 + C) = Real.log (Real.exp (120 * (1 + C))) := (Real.log_exp _).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos _) h1
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  -- Piece 1: `‖schurValue (n^2) z‖ ≤ ‖h_{n^2}‖^2 + ‖h_{n^2 - 1}‖^2`
  have hm1 : 1 ≤ n ^ 2 := by nlinarith
  have hschur := norm_schurValue_le hn2 (n ^ 2) hm1 z hz
  -- Pieces 2 & 3: bound `‖h_k‖` for `k = n^2` and `k = n^2 - 1`
  let R : ℝ := 1 - 1 / (n : ℝ)
  have hR0 : 0 < R := by
    dsimp [R]; have : 1 / (n : ℝ) < 1 := (div_lt_one hn_pos).mpr (by linarith); linarith
  have hR1 : R < 1 := by
    dsimp [R]; have : 0 < 1 / (n : ℝ) := by positivity
    linarith
  let B : ℝ := (n : ℝ) ^ ((4 / 9 : ℝ) * ((n : ℝ) + 3 * C * Real.log (n : ℝ))) * (12 : ℝ) ^ n
  have hB0 : 0 ≤ B := by positivity
  have hcircle : ∀ θ : ℝ, ∏ j : Fin n, ‖1 - z j * (R : ℂ) * Complex.exp (Complex.I * θ)‖⁻¹ ≤ B :=
    fun θ => circle_prod_bound hn12 z hz hC hpow θ
  have hhm : ∀ k : ℕ, k ≤ n ^ 2 → ‖evalH z Finset.univ k‖ ≤ Real.exp (2 * (n : ℝ)) * B := by
    intro k hk
    have h1 := norm_evalH_le_of_circle_bound z hz k hR0 hR1 hB0 hcircle
    have h2 := inv_R_pow_le_exp hn12 k hk
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hB0)
  have hschur2 : ‖schurValue (n ^ 2) z‖ ≤ 2 * (Real.exp (2 * (n : ℝ)) * B) ^ 2 := by
    have h1 := hhm (n ^ 2) le_rfl
    have h2 := hhm (n ^ 2 - 1) (Nat.sub_le _ _)
    have hsq1 : ‖evalH z Finset.univ (n ^ 2)‖ ^ 2 ≤ (Real.exp (2 * (n : ℝ)) * B) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hsq2 : ‖evalH z Finset.univ (n ^ 2 - 1)‖ ^ 2 ≤ (Real.exp (2 * (n : ℝ)) * B) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2 2
    linarith
  -- Piece 4: compare with `weylDimension n (n^2) ^ (1 - 1/3)`
  have hweyl := weylDimension_ge hn3
  have hweyl_pos : 0 ≤ (n : ℝ) ^ (2 * (n - 2)) := by positivity
  have hweyl_pow :
      ((n : ℝ) ^ (2 * (n - 2))) ^ (1 - (1 / 3 : ℝ)) ≤
        weylDimension n (n ^ 2) ^ (1 - (1 / 3 : ℝ)) :=
    Real.rpow_le_rpow hweyl_pos hweyl (by norm_num)
  refine hschur2.trans (le_trans ?_ hweyl_pow)
  -- Compare via `Real.exp` / `Real.log`
  have hB_pos : 0 < B := by positivity
  have hlhs_pos : 0 < 2 * (Real.exp (2 * (n : ℝ)) * B) ^ 2 := by positivity
  have hrhs_pos : 0 < ((n : ℝ) ^ (2 * (n - 2))) ^ (1 - (1 / 3 : ℝ)) := by positivity
  rw [← Real.exp_log hlhs_pos, ← Real.exp_log hrhs_pos]
  apply Real.exp_le_exp.mpr
  have hlog_lhs :
      Real.log (2 * (Real.exp (2 * (n : ℝ)) * B) ^ 2) =
        Real.log 2 + 4 * (n : ℝ) +
          (8 / 9 : ℝ) * ((n : ℝ) + 3 * C * Real.log (n : ℝ)) * Real.log (n : ℝ) +
          2 * (n : ℝ) * Real.log 12 := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      Real.log_mul (Real.exp_pos _).ne' hB_pos.ne', Real.log_exp]
    dsimp [B]
    rw [Real.log_mul (Real.rpow_pos_of_pos hn_pos _).ne' (by positivity),
      Real.log_rpow hn_pos, Real.log_pow]
    ring
  have hlog_rhs :
      Real.log (((n : ℝ) ^ (2 * (n - 2))) ^ (1 - (1 / 3 : ℝ))) =
        (4 / 3 : ℝ) * ((n : ℝ) - 2) * Real.log (n : ℝ) := by
    rw [Real.log_rpow (by positivity), Real.log_pow]
    have hcast : ((2 * (n - 2) : ℕ) : ℝ) = 2 * ((n : ℝ) - 2) := by
      rw [Nat.cast_mul, Nat.cast_sub (by omega : 2 ≤ n)]
      norm_num
    rw [hcast]
    ring
  rw [hlog_lhs, hlog_rhs]
  have hlog2_le : Real.log 2 ≤ 1 := by
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) this
      _ = 1 := Real.log_exp 1
  have hlog12_le : Real.log 12 ≤ 3 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2 : (12 : ℝ) ≤ Real.exp 3 := by
      have : (2.5 : ℝ) ≤ Real.exp 1 := by
        have h3 := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
        simp [Finset.sum_range_succ, Nat.factorial] at h3
        linarith
      calc (12 : ℝ) ≤ (2.5 : ℝ) ^ 3 := by norm_num
        _ ≤ Real.exp 1 ^ 3 := pow_le_pow_left₀ (by norm_num) this 3
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    calc Real.log 12 ≤ Real.log (Real.exp 3) := Real.log_le_log (by norm_num) h2
      _ = 3 := Real.log_exp 3
  have hlog_sq : Real.log (n : ℝ) ^ 2 ≤ 4 * (n : ℝ) := log_sq_le_four_mul (by linarith)
  -- Remaining gap: `(4/9) * n * log n` vs `1 + 10*n + (32/3)*C*n + (8/3)*log n`
  have hterm_log : (8 / 3 : ℝ) * Real.log (n : ℝ) ≤ (1 / 3 : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by
    nlinarith
  have hterm_main :
      (1 : ℝ) + 4 * (n : ℝ) + 6 * (n : ℝ) + (8 / 3 : ℝ) * C * (4 * (n : ℝ)) ≤
        (1 / 9 : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by
    nlinarith
  have hC_sq : (8 / 9 : ℝ) * (3 * C * Real.log (n : ℝ)) * Real.log (n : ℝ) ≤
      (8 / 3 : ℝ) * C * (4 * (n : ℝ)) := by
    have : (8 / 9 : ℝ) * (3 * C * Real.log (n : ℝ)) * Real.log (n : ℝ) =
        (8 / 3 : ℝ) * C * Real.log (n : ℝ) ^ 2 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hlog_sq (by positivity)
  nlinarith

end Mo244055Proof

theorem OMA.solution : type_of% @OMA.S_mo_244055.main :=
  Mo244055Proof.main_bound
