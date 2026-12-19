import OMAStatements.S_mo_379026

/-!
# Loewy structure of `k[S_4]` in characteristic `2`

Proves `OMA.S_mo_379026.main` for an arbitrary field `k` of characteristic `2`:
1. Constructs the `1`-dimensional trivial `k[S_4]`-module `S1` and the `2`-dimensional simple
   module `S2` (inflated from `S_4 / V_4 ≃ S_3`), proving both are simple.
2. Uses a computable `BitVec 24` encoding of `F_2[S_4]` embedded into `k[S_4]` to prove that
   `Ring.jacobson (k[S_4]) = ker Phi`, where `Phi : k[S_4] -> k × M_2(k)`, that
   `ker Phi` is generated as a left ideal by `{1 + (0 1)(2 3), 1 + (0 2)(1 3), sum_{h ∈ S_3} h}`,
   and that `(Ring.jacobson (k[S_4]))^4 = ⊥` while `(Ring.jacobson (k[S_4]))^3 ≠ ⊥`.
3. Decomposes `k[S_4] ≃ₗ P1 × P2 × P2` via three orthogonal idempotents in `k[S_3] ⊆ k[S_4]`,
   computes explicit `8`-element `k`-bases adapted to the radical filtration of `P1` and `P2`,
   proves indecomposability via Nakayama's lemma, classifies all simple `k[S_4]`-modules,
   and identifies all Loewy layers `J^r P_i / J^{r+1} P_i`.
-/

namespace OMA.P_mo_379026

open scoped BigOperators

section PermData

private def permTuples : Vector (Fin 4 × Fin 4 × Fin 4 × Fin 4) 24 := #v[
  (0, 1, 2, 3),
  (0, 1, 3, 2),
  (0, 2, 1, 3),
  (0, 2, 3, 1),
  (0, 3, 1, 2),
  (0, 3, 2, 1),
  (1, 0, 2, 3),
  (1, 0, 3, 2),
  (1, 2, 0, 3),
  (1, 2, 3, 0),
  (1, 3, 0, 2),
  (1, 3, 2, 0),
  (2, 0, 1, 3),
  (2, 0, 3, 1),
  (2, 1, 0, 3),
  (2, 1, 3, 0),
  (2, 3, 0, 1),
  (2, 3, 1, 0),
  (3, 0, 1, 2),
  (3, 0, 2, 1),
  (3, 1, 0, 2),
  (3, 1, 2, 0),
  (3, 2, 0, 1),
  (3, 2, 1, 0)
]

private def permFun (i : Fin 24) (x : Fin 4) : Fin 4 :=
  let t := permTuples.get i
  match x with
  | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2.1 | 3 => t.2.2.2

private def invTable : Vector (Fin 24) 24 := #v[0, 1, 2, 4, 3, 5, 6, 7, 12, 18, 13, 19, 8, 10, 14, 20, 16, 22, 9, 11, 15, 21, 17, 23]

private def invIdx (i : Fin 24) : Fin 24 := invTable.get i

private lemma permFun_left_inv (i : Fin 24) (x : Fin 4) : permFun (invIdx i) (permFun i x) = x := by
  revert i x; decide

private lemma permFun_right_inv (i : Fin 24) (x : Fin 4) : permFun i (permFun (invIdx i) x) = x := by
  revert i x; decide

private def permTable (i : Fin 24) : Equiv.Perm (Fin 4) where
  toFun := permFun i
  invFun := permFun (invIdx i)
  left_inv := permFun_left_inv i
  right_inv := permFun_right_inv i

private lemma permTable_inj : Function.Injective permTable := by
  intro i j hij
  have h : ∀ i j : Fin 24, (∀ x : Fin 4, permFun i x = permFun j x) → i = j := by decide
  exact h i j (fun x => Equiv.congr_fun hij x)

private lemma permTable_surj : Function.Surjective permTable := by
  intro g
  have h : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      ∃ i : Fin 24, permFun i 0 = a ∧ permFun i 1 = b ∧ permFun i 2 = c ∧ permFun i 3 = d := by decide
  obtain ⟨i, h0, h1, h2, h3⟩ := h (g 0) (g 1) (g 2) (g 3)
    (g.injective.ne (by decide)) (g.injective.ne (by decide)) (g.injective.ne (by decide))
    (g.injective.ne (by decide)) (g.injective.ne (by decide)) (g.injective.ne (by decide))
  refine ⟨i, Equiv.ext fun x => ?_⟩
  fin_cases x <;> assumption

private noncomputable def permEquiv : Fin 24 ≃ Equiv.Perm (Fin 4) :=
  Equiv.ofBijective permTable ⟨permTable_inj, permTable_surj⟩

private def mulTable : Vector (Vector (Fin 24) 24) 24 := #v[
  #v[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23],
  #v[1, 0, 4, 5, 2, 3, 7, 6, 10, 11, 8, 9, 18, 19, 20, 21, 22, 23, 12, 13, 14, 15, 16, 17],
  #v[2, 3, 0, 1, 5, 4, 12, 13, 14, 15, 16, 17, 6, 7, 8, 9, 10, 11, 19, 18, 22, 23, 20, 21],
  #v[3, 2, 5, 4, 0, 1, 13, 12, 16, 17, 14, 15, 19, 18, 22, 23, 20, 21, 6, 7, 8, 9, 10, 11],
  #v[4, 5, 1, 0, 3, 2, 18, 19, 20, 21, 22, 23, 7, 6, 10, 11, 8, 9, 13, 12, 16, 17, 14, 15],
  #v[5, 4, 3, 2, 1, 0, 19, 18, 22, 23, 20, 21, 13, 12, 16, 17, 14, 15, 7, 6, 10, 11, 8, 9],
  #v[6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5, 14, 15, 12, 13, 17, 16, 20, 21, 18, 19, 23, 22],
  #v[7, 6, 10, 11, 8, 9, 1, 0, 4, 5, 2, 3, 20, 21, 18, 19, 23, 22, 14, 15, 12, 13, 17, 16],
  #v[8, 9, 6, 7, 11, 10, 14, 15, 12, 13, 17, 16, 0, 1, 2, 3, 4, 5, 21, 20, 23, 22, 18, 19],
  #v[9, 8, 11, 10, 6, 7, 15, 14, 17, 16, 12, 13, 21, 20, 23, 22, 18, 19, 0, 1, 2, 3, 4, 5],
  #v[10, 11, 7, 6, 9, 8, 20, 21, 18, 19, 23, 22, 1, 0, 4, 5, 2, 3, 15, 14, 17, 16, 12, 13],
  #v[11, 10, 9, 8, 7, 6, 21, 20, 23, 22, 18, 19, 15, 14, 17, 16, 12, 13, 1, 0, 4, 5, 2, 3],
  #v[12, 13, 14, 15, 16, 17, 2, 3, 0, 1, 5, 4, 8, 9, 6, 7, 11, 10, 22, 23, 19, 18, 21, 20],
  #v[13, 12, 16, 17, 14, 15, 3, 2, 5, 4, 0, 1, 22, 23, 19, 18, 21, 20, 8, 9, 6, 7, 11, 10],
  #v[14, 15, 12, 13, 17, 16, 8, 9, 6, 7, 11, 10, 2, 3, 0, 1, 5, 4, 23, 22, 21, 20, 19, 18],
  #v[15, 14, 17, 16, 12, 13, 9, 8, 11, 10, 6, 7, 23, 22, 21, 20, 19, 18, 2, 3, 0, 1, 5, 4],
  #v[16, 17, 13, 12, 15, 14, 22, 23, 19, 18, 21, 20, 3, 2, 5, 4, 0, 1, 9, 8, 11, 10, 6, 7],
  #v[17, 16, 15, 14, 13, 12, 23, 22, 21, 20, 19, 18, 9, 8, 11, 10, 6, 7, 3, 2, 5, 4, 0, 1],
  #v[18, 19, 20, 21, 22, 23, 4, 5, 1, 0, 3, 2, 10, 11, 7, 6, 9, 8, 16, 17, 13, 12, 15, 14],
  #v[19, 18, 22, 23, 20, 21, 5, 4, 3, 2, 1, 0, 16, 17, 13, 12, 15, 14, 10, 11, 7, 6, 9, 8],
  #v[20, 21, 18, 19, 23, 22, 10, 11, 7, 6, 9, 8, 4, 5, 1, 0, 3, 2, 17, 16, 15, 14, 13, 12],
  #v[21, 20, 23, 22, 18, 19, 11, 10, 9, 8, 7, 6, 17, 16, 15, 14, 13, 12, 4, 5, 1, 0, 3, 2],
  #v[22, 23, 19, 18, 21, 20, 16, 17, 13, 12, 15, 14, 5, 4, 3, 2, 1, 0, 11, 10, 9, 8, 7, 6],
  #v[23, 22, 21, 20, 19, 18, 17, 16, 15, 14, 13, 12, 11, 10, 9, 8, 7, 6, 5, 4, 3, 2, 1, 0]
]

private def mulIdx (i j : Fin 24) : Fin 24 := (mulTable.get i).get j

private lemma permTable_mul (i j : Fin 24) : permTable i * permTable j = permTable (mulIdx i j) := by
  have h : ∀ i j : Fin 24, ∀ x : Fin 4, permFun i (permFun j x) = permFun (mulIdx i j) x := by decide
  exact Equiv.ext (h i j)

private lemma permTable_zero : permTable 0 = 1 := by
  refine Equiv.ext fun x => ?_
  fin_cases x <;> rfl

private lemma closure_tau01_c4 :
    Subgroup.closure ({permTable ⟨6, by decide⟩, permTable ⟨9, by decide⟩} : Set (Equiv.Perm (Fin 4))) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  have hc4_cyc : (permTable ⟨9, by decide⟩).IsCycle := by
    refine ⟨0, by decide, fun x hx => ?_⟩
    fin_cases x
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  have hc4_sup : (permTable ⟨9, by decide⟩).support = Finset.univ := by
    ext x
    fin_cases x <;> simp [Equiv.Perm.mem_support] <;> decide
  have hswap : Equiv.swap (0 : Fin 4) ((permTable ⟨9, by decide⟩) 0) = permTable ⟨6, by decide⟩ := by
    ext x; fin_cases x <;> rfl
  have htop := Equiv.Perm.closure_cycle_adjacent_swap hc4_cyc hc4_sup (0 : Fin 4)
  rw [hswap] at htop
  have hmem : g ∈ Subgroup.closure
      ({permTable ⟨9, by decide⟩, permTable ⟨6, by decide⟩} : Set (Equiv.Perm (Fin 4))) := by
    rw [htop]; trivial
  simpa [Set.pair_comm] using hmem

end PermData

section BitVecAlg

private def xorLoop : ℕ → (ℕ → BitVec 24) → BitVec 24
  | 0, _ => 0#24
  | n + 1, f => xorLoop n f ^^^ f n

private def mulRow (i : Fin 24) (b : BitVec 24) : BitVec 24 :=
  xorLoop 24 fun j =>
    if hj : j < 24 then
      if b.getLsbD j then 1#24 <<< (mulIdx i ⟨j, hj⟩).val else 0#24
    else 0#24

private def mul24 (a b : BitVec 24) : BitVec 24 :=
  xorLoop 24 fun i =>
    if hi : i < 24 then
      if a.getLsbD i then mulRow ⟨i, hi⟩ b else 0#24
    else 0#24

private def dotLoop : ℕ → BitVec 24 → BitVec 24 → Bool
  | 0, _, _ => false
  | n + 1, w, a => xor (dotLoop n w a) (w.getLsbD n && a.getLsbD n)

private def dot24 (w a : BitVec 24) : Bool := dotLoop 24 w a

section Char2
variable (k : Type*) [Field k] [CharP k 2]

private abbrev A4 (k : Type*) [Field k] := MonoidAlgebra k (Equiv.Perm (Fin 4))

private lemma two_eq_zero_k : (2 : k) = 0 := CharP.cast_eq_zero k 2

private lemma one_add_one_k : (1 : k) + 1 = 0 := by
  have h : (2 : k) = 0 := two_eq_zero_k k
  rwa [← one_add_one_eq_two] at h

private lemma neg_eq_self_k (x : k) : -x = x := by
  rw [neg_eq_iff_add_eq_zero]
  calc x + x = (1 + 1) * x := by ring
    _ = 0 * x := by rw [one_add_one_k k]
    _ = 0 := zero_mul x

private noncomputable def coeffHom : A4 k →+ (Equiv.Perm (Fin 4) →₀ k) where
  toFun := MonoidAlgebra.coeff
  map_zero' := MonoidAlgebra.coeff_zero
  map_add' := MonoidAlgebra.coeff_add

private noncomputable def toAlg (a : BitVec 24) : A4 k :=
  ∑ i : Fin 24, if a.getLsbD i.val then MonoidAlgebra.single (permTable i) (1 : k) else 0

omit [CharP k 2] in
private lemma toAlg_zero : toAlg k 0#24 = 0 := by
  simp [toAlg]

omit [CharP k 2] in
private lemma toAlg_shift (i : Fin 24) :
    toAlg k (1#24 <<< i.val) = MonoidAlgebra.single (permTable i) (1 : k) := by
  unfold toAlg
  have hbit : ∀ i j : Fin 24, (1#24 <<< i.val).getLsbD j.val = decide (j = i) := by decide
  simp_rw [hbit i]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · intro hi; exact absurd (Finset.mem_univ i) hi

omit [CharP k 2] in
private lemma toAlg_one : toAlg k 1#24 = 1 := by
  have h1 : (1#24 : BitVec 24) = 1#24 <<< (0 : Fin 24).val := by decide
  rw [h1, toAlg_shift k 0, permTable_zero]
  rfl

private lemma toAlg_xor (a b : BitVec 24) : toAlg k (a ^^^ b) = toAlg k a + toAlg k b := by
  simp only [toAlg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [BitVec.getLsbD_xor]
  cases ha : a.getLsbD i.val <;> cases hb : b.getLsbD i.val <;> simp
  rw [← MonoidAlgebra.single_add, one_add_one_k k, MonoidAlgebra.single_zero]

private lemma toAlg_xorLoop (n : ℕ) (hn : n ≤ 24) (f : ℕ → BitVec 24) :
    toAlg k (xorLoop n f) = ∑ i : Fin n, toAlg k (f i.val) := by
  induction n with
  | zero => simp [xorLoop, toAlg_zero]
  | succ n ih =>
    rw [xorLoop, toAlg_xor, ih (Nat.le_of_succ_le hn), Fin.sum_univ_castSucc]
    simp

private lemma toAlg_mulRow (i : Fin 24) (b : BitVec 24) :
    toAlg k (mulRow i b) =
      MonoidAlgebra.single (permTable i) (1 : k) * toAlg k b := by
  unfold mulRow
  rw [toAlg_xorLoop k 24 le_rfl]
  calc
    (∑ j : Fin 24, toAlg k (if hj : j.val < 24 then
        if b.getLsbD j.val then 1#24 <<< (mulIdx i ⟨j.val, hj⟩).val else 0#24 else 0#24))
      = ∑ j : Fin 24, if b.getLsbD j.val then
          MonoidAlgebra.single (permTable i) (1 : k) * MonoidAlgebra.single (permTable j) (1 : k)
        else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [dif_pos j.isLt]
          split_ifs with hb
          · rw [toAlg_shift, MonoidAlgebra.single_mul_single, one_mul, permTable_mul]
          · exact toAlg_zero k
    _ = MonoidAlgebra.single (permTable i) (1 : k) * toAlg k b := by
          unfold toAlg
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs <;> simp

private lemma toAlg_mul (a b : BitVec 24) : toAlg k (mul24 a b) = toAlg k a * toAlg k b := by
  unfold mul24
  rw [toAlg_xorLoop k 24 le_rfl]
  calc
    (∑ i : Fin 24, toAlg k (if hi : i.val < 24 then
        if a.getLsbD i.val then mulRow ⟨i.val, hi⟩ b else 0#24 else 0#24))
      = ∑ i : Fin 24,
          (if a.getLsbD i.val then MonoidAlgebra.single (permTable i) (1 : k) else 0) * toAlg k b := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [dif_pos i.isLt]
          split_ifs with ha
          · exact toAlg_mulRow k ⟨i.val, i.isLt⟩ b
          · rw [toAlg_zero, zero_mul]
    _ = toAlg k a * toAlg k b := by
          rw [← Finset.sum_mul]; rfl

omit [CharP k 2] in
private noncomputable def dotAlg (w : BitVec 24) : A4 k →ₗ[k] k where
  toFun x := ∑ i : Fin 24, if w.getLsbD i.val then x.coeff (permTable i) else 0
  map_add' x y := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [MonoidAlgebra.coeff_add]
  map_smul' c x := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [MonoidAlgebra.coeff_smul, smul_eq_mul]

omit [CharP k 2] in
private lemma single_coeff_perm (i j : Fin 24) (c : k) :
    (MonoidAlgebra.single (permTable i) c).coeff (permTable j) = if i = j then c else 0 := by
  rw [MonoidAlgebra.coeff_single, Finsupp.single_apply]
  simp_rw [permTable_inj.eq_iff]

omit [CharP k 2] in
private lemma coeff_sum_apply {ι : Type*} (s : Finset ι) (f : ι → A4 k) (g : Equiv.Perm (Fin 4)) :
    (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := by
  change (coeffHom k (∑ i ∈ s, f i)) g = _
  rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  rfl

omit [CharP k 2] in
private lemma toAlg_coeff (a : BitVec 24) (j : Fin 24) :
    (toAlg k a).coeff (permTable j) = if a.getLsbD j.val then (1 : k) else 0 := by
  unfold toAlg
  rw [coeff_sum_apply]
  rw [Finset.sum_eq_single j]
  · split_ifs with ha
    · rw [single_coeff_perm, if_pos rfl]
    · simp
  · intro i _ hij
    split_ifs with ha
    · rw [single_coeff_perm, if_neg hij]
    · simp
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma dotAlg_toAlg (w a : BitVec 24) :
    dotAlg k w (toAlg k a) = if dot24 w a then (1 : k) else 0 := by
  unfold dotAlg dot24
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  have hgen : ∀ n (hn : n ≤ 24),
      (∑ i : Fin n, if w.getLsbD i.val then (toAlg k a).coeff (permTable ⟨i.val, by omega⟩) else 0) =
      if dotLoop n w a then (1 : k) else 0 := by
    intro n hn
    induction n with
    | zero => simp [dotLoop]
    | succ n ih =>
      rw [Fin.sum_univ_castSucc, dotLoop]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hn), toAlg_coeff]
      cases dotLoop n w a <;> cases w.getLsbD n <;> cases a.getLsbD n <;>
        simp [one_add_one_k k]
  exact hgen 24 le_rfl

omit [CharP k 2] in
private lemma alg_eq_sum_toAlg (x : A4 k) :
    x = ∑ i : Fin 24, x.coeff (permTable i) • toAlg k (1#24 <<< i.val) := by
  have hx : x = ∑ g : Equiv.Perm (Fin 4), x.coeff g • MonoidAlgebra.single g (1 : k) := by
    apply MonoidAlgebra.coeff_injective
    ext g
    rw [coeff_sum_apply]
    simp only [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single]
    rw [Finset.sum_eq_single g]
    · simp
    · intro h _ hg; simp [hg]
    · intro hg; exact absurd (Finset.mem_univ g) hg
  conv_lhs => rw [hx, ← Equiv.sum_comp permEquiv]
  refine Finset.sum_congr rfl fun i _ => ?_
  change x.coeff (permTable i) • MonoidAlgebra.single (permTable i) (1 : k) = _
  rw [toAlg_shift]

omit [CharP k 2] in
private lemma finrank_A4 : Module.finrank k (A4 k) = 24 := by
  have hbit_eq : ∀ a b : Fin 24, (1#24 <<< a.val).getLsbD b.val = decide (b = a) := by decide
  let b : Module.Basis (Fin 24) k (A4 k) := Module.Basis.mk
    (v := fun i => toAlg k (1#24 <<< i.val))
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h0 := congrArg (fun z : A4 k => z.coeff (permTable i)) hc
      rw [coeff_sum_apply, Finset.sum_eq_single i] at h0
      · simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, toAlg_coeff,
          hbit_eq i i, decide_true, ↓reduceIte, mul_one, MonoidAlgebra.coeff_zero,
          Finsupp.coe_zero, Pi.zero_apply] at h0
        exact h0
      · intro j _ hij
        simp only [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, toAlg_coeff, hbit_eq j i]
        rw [if_neg (by simp [hij.symm]), mul_zero]
      · intro hi; exact absurd (Finset.mem_univ i) hi)
    (by
      intro x _
      rw [alg_eq_sum_toAlg k x]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

end Char2
end BitVecAlg

section SimpleModules

private def pairCode (a b : Fin 4) : Fin 3 :=
  if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then 0
  else if (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) then 1
  else 2

private def toS3Table (i : Fin 24) (j : Fin 3) : Fin 3 :=
  match j with
  | 0 => pairCode (permFun i 0) (permFun i 1)
  | 1 => pairCode (permFun i 0) (permFun i 2)
  | 2 => pairCode (permFun i 0) (permFun i 3)

private def toS3Perm (i : Fin 24) : Equiv.Perm (Fin 3) where
  toFun := toS3Table i
  invFun := toS3Table (invIdx i)
  left_inv := by
    have h : ∀ i : Fin 24, ∀ j : Fin 3, toS3Table (invIdx i) (toS3Table i j) = j := by decide
    exact h i
  right_inv := by
    have h : ∀ i : Fin 24, ∀ j : Fin 3, toS3Table i (toS3Table (invIdx i) j) = j := by decide
    exact h i

private noncomputable def toS3 : Equiv.Perm (Fin 4) →* Equiv.Perm (Fin 3) where
  toFun g := toS3Perm (permEquiv.symm g)
  map_one' := by
    have h0 : permEquiv.symm (1 : Equiv.Perm (Fin 4)) = 0 :=
      permEquiv.symm_apply_eq.mpr permTable_zero.symm
    rw [h0]
    ext j; fin_cases j <;> rfl
  map_mul' g h := by
    obtain ⟨i, rfl⟩ := permTable_surj g
    obtain ⟨j, rfl⟩ := permTable_surj h
    rw [permTable_mul]
    have hi : permEquiv.symm (permTable i) = i := @Equiv.symm_apply_apply _ _ permEquiv i
    have hj : permEquiv.symm (permTable j) = j := @Equiv.symm_apply_apply _ _ permEquiv j
    have hij : permEquiv.symm (permTable (mulIdx i j)) = mulIdx i j :=
      @Equiv.symm_apply_apply _ _ permEquiv (mulIdx i j)
    rw [hi, hj, hij]
    have hm : ∀ i j : Fin 24, ∀ x : Fin 3,
        toS3Table (mulIdx i j) x = toS3Table i (toS3Table j x) := by decide
    exact Equiv.ext (hm i j)

private lemma toS3_permTable (i : Fin 24) (j : Fin 3) :
    toS3 (permTable i) j = toS3Table i j := by
  change toS3Perm (permEquiv.symm (permEquiv i)) j = _
  rw [@Equiv.symm_apply_apply _ _ permEquiv i]; rfl

private lemma toS3_inv_permTable (i : Fin 24) (j : Fin 3) :
    (toS3 (permTable i))⁻¹ j = toS3Table (invIdx i) j := by
  change (toS3Perm (permEquiv.symm (permEquiv i)))⁻¹ j = _
  rw [@Equiv.symm_apply_apply _ _ permEquiv i]; rfl

private structure S1 (k : Type*) where
  val : k

section
variable (k : Type*) [Field k] [CharP k 2]

private instance : Zero (S1 k) := ⟨⟨0⟩⟩
private instance : Add (S1 k) := ⟨fun x y => ⟨x.val + y.val⟩⟩
private instance : Neg (S1 k) := ⟨fun x => ⟨-x.val⟩⟩
private instance : Sub (S1 k) := ⟨fun x y => ⟨x.val - y.val⟩⟩
private instance : SMul ℕ (S1 k) := ⟨fun n x => ⟨n • x.val⟩⟩
private instance : SMul ℤ (S1 k) := ⟨fun n x => ⟨n • x.val⟩⟩
private instance : SMul k (S1 k) := ⟨fun c x => ⟨c * x.val⟩⟩

omit [Field k] [CharP k 2] in
private lemma S1_val_inj : Function.Injective (S1.val : S1 k → k) :=
  fun x y h => by cases x; cases y; congr

private instance : AddCommGroup (S1 k) :=
  Function.Injective.addCommGroup S1.val (S1_val_inj k)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

private instance : Module k (S1 k) :=
  Function.Injective.module k ⟨⟨S1.val, rfl⟩, fun _ _ => rfl⟩ (S1_val_inj k) (fun _ _ => rfl)

private noncomputable def aug : A4 k →ₐ[k] k :=
  MonoidAlgebra.lift k k (Equiv.Perm (Fin 4)) (1 : Equiv.Perm (Fin 4) →* k)

omit [CharP k 2] in
private lemma aug_single (g : Equiv.Perm (Fin 4)) (c : k) :
    aug k (MonoidAlgebra.single g c) = c := by
  unfold aug
  rw [MonoidAlgebra.lift_single]
  simp

omit [CharP k 2] in
private lemma aug_toAlg (a : BitVec 24) :
    aug k (toAlg k a) = dotAlg k 0xffffff#24 (toAlg k a) := by
  have h1 : ∀ i : Fin 24, (0xffffff#24 : BitVec 24).getLsbD i.val = true := by decide
  have lhs_eq : aug k (toAlg k a) = ∑ i : Fin 24, if a.getLsbD i.val then (1 : k) else 0 := by
    unfold toAlg
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp [aug_single]
  have rhs_eq : dotAlg k 0xffffff#24 (toAlg k a) = ∑ i : Fin 24, if a.getLsbD i.val then (1 : k) else 0 := by
    unfold dotAlg
    dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1 i, if_pos rfl, toAlg_coeff]
  rw [lhs_eq, rhs_eq]

private noncomputable instance : Module (A4 k) (S1 k) :=
  Module.compHom (S1 k) (aug k).toRingHom

private instance : IsScalarTower k (A4 k) (S1 k) where
  smul_assoc c a x := by
    apply S1_val_inj k
    change aug k (c • a) * x.val = c * (aug k a * x.val)
    rw [map_smul, smul_eq_mul, mul_assoc]

omit [CharP k 2] in
private lemma smul_S1_val (a : A4 k) (x : S1 k) : (a • x).val = aug k a * x.val := rfl

private def S1Equiv : S1 k ≃ₗ[k] k where
  toFun := S1.val
  invFun := S1.mk
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [CharP k 2] in
private lemma finrank_S1 : Module.finrank k (S1 k) = 1 := by
  rw [(S1Equiv k).finrank_eq, Module.finrank_self]

omit [CharP k 2] in
private lemma isSimple_S1 : IsSimpleModule (A4 k) (S1 k) := by
  rw [isSimpleModule_iff]
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun M => ?_ }
  · have : (⟨1⟩ : S1 k) ∈ (⊥ : Submodule (A4 k) (S1 k)) := by rw [h]; trivial
    rw [Submodule.mem_bot] at this
    exact one_ne_zero (congrArg S1.val this)
  · by_cases hm : ∃ x : S1 k, x ∈ M ∧ x ≠ 0
    · right
      obtain ⟨x, hxM, hx0⟩ := hm
      have hxval : x.val ≠ 0 := fun h => hx0 (S1_val_inj k h)
      rw [eq_top_iff]
      intro y _
      have hy : y = ((y.val * x.val⁻¹) • (1 : A4 k)) • x := by
        apply S1_val_inj k
        rw [smul_S1_val, map_smul, map_one, smul_eq_mul, mul_one, mul_assoc, inv_mul_cancel₀ hxval, mul_one]
      rw [hy]
      exact M.smul_mem _ hxM
    · left
      push Not at hm
      rw [eq_bot_iff]
      intro x hx
      exact hm x hx

-- S2: 2-dimensional simple A-module
private def s2Submodule : Submodule k (Fin 3 → k) where
  carrier := { v : Fin 3 → k | v 0 + v 1 + v 2 = 0 }
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change a 0 + a 1 + a 2 = 0 at ha
    change b 0 + b 1 + b 2 = 0 at hb
    change (a 0 + b 0) + (a 1 + b 1) + (a 2 + b 2) = 0
    linear_combination ha + hb
  smul_mem' c a ha := by
    change a 0 + a 1 + a 2 = 0 at ha
    change (c * a 0) + (c * a 1) + (c * a 2) = 0
    linear_combination c * ha

private abbrev S2 := ↥(s2Submodule k)

private noncomputable def rep2Fun (g : Equiv.Perm (Fin 4)) : S2 k →ₗ[k] S2 k where
  toFun v := ⟨fun i => v.1 ((toS3 g)⁻¹ i), by
    change v.1 ((toS3 g)⁻¹ 0) + v.1 ((toS3 g)⁻¹ 1) + v.1 ((toS3 g)⁻¹ 2) = 0
    have hv : ∑ j : Fin 3, v.1 j = 0 := by
      have h0 : v.1 0 + v.1 1 + v.1 2 = 0 := v.2
      simpa [Fin.sum_univ_three, add_assoc] using h0
    have hs : (∑ i : Fin 3, v.1 ((toS3 g)⁻¹ i)) = ∑ j : Fin 3, v.1 j :=
      Equiv.sum_comp (toS3 g)⁻¹ v.1
    simpa [Fin.sum_univ_three, add_assoc] using hs.trans hv⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def rep2Hom : Equiv.Perm (Fin 4) →* Module.End k (S2 k) where
  toFun := rep2Fun k
  map_one' := by
    ext v i; simp [rep2Fun]
  map_mul' g h := by
    ext v i
    simp [rep2Fun, map_mul, mul_inv_rev]

private noncomputable def algToEndS2 : A4 k →ₐ[k] Module.End k (S2 k) :=
  MonoidAlgebra.lift k (Module.End k (S2 k)) (Equiv.Perm (Fin 4)) (rep2Hom k)

private noncomputable instance : Module (A4 k) (S2 k) :=
  Module.compHom (S2 k) (algToEndS2 k).toRingHom

private instance : IsScalarTower k (A4 k) (S2 k) where
  smul_assoc c a v := by
    change algToEndS2 k (c • a) v = c • (algToEndS2 k a v)
    rw [map_smul, LinearMap.smul_apply]

omit [CharP k 2] in
private lemma smul_single_S2 (g : Equiv.Perm (Fin 4)) (v : S2 k) :
    (MonoidAlgebra.single g (1 : k)) • v = rep2Fun k g v := by
  change algToEndS2 k (MonoidAlgebra.single g (1 : k)) v = rep2Fun k g v
  unfold algToEndS2
  rw [MonoidAlgebra.lift_single, one_smul]
  rfl

private def eS2 : S2 k ≃ₗ[k] (Fin 2 → k) where
  toFun v := ![v.1 0, v.1 2]
  invFun w := ⟨![w 0, w 0 + w 1, w 1], by
    change w 0 + (w 0 + w 1) + w 1 = 0
    calc w 0 + (w 0 + w 1) + w 1 = (1 + 1) * w 0 + (1 + 1) * w 1 := by ring
      _ = 0 := by rw [one_add_one_k k]; ring⟩
  left_inv v := by
    ext i
    fin_cases i
    · rfl
    · change v.1 0 + v.1 2 = v.1 1
      have hv : v.1 0 + v.1 1 + v.1 2 = 0 := v.2
      have hsub : v.1 1 = -(v.1 0 + v.1 2) := eq_neg_of_add_eq_zero_left (by linear_combination hv)
      rw [hsub, neg_eq_self_k k]
    · rfl
  right_inv w := by
    ext i; fin_cases i <;> rfl
  map_add' x y := by ext i; fin_cases i <;> rfl
  map_smul' c x := by ext i; fin_cases i <;> rfl

private lemma finrank_S2 : Module.finrank k (S2 k) = 2 := by
  rw [LinearEquiv.finrank_eq (eS2 k), Module.finrank_fin_fun]

private lemma isSimple_S2 : IsSimpleModule (A4 k) (S2 k) := by
  rw [isSimpleModule_iff]
  let b0 : S2 k := (eS2 k).symm ![1, 0]
  let b1 : S2 k := (eS2 k).symm ![0, 1]
  have hb0_ne : b0 ≠ 0 := by
    intro h
    have := congrArg (fun x : S2 k => (eS2 k x) 0) h
    simp [b0] at this
  refine { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun W => ?_ }
  · have : b0 ∈ (⊥ : Submodule (A4 k) (S2 k)) := by rw [h]; trivial
    rw [Submodule.mem_bot] at this
    exact hb0_ne this
  · by_cases hw : ∃ w : S2 k, w ∈ W ∧ w ≠ 0
    · right
      obtain ⟨w, hwW, hw0⟩ := hw
      have hnot_all_eq : ¬ (w.1 0 = w.1 1 ∧ w.1 1 = w.1 2) := by
        rintro ⟨h01, h12⟩
        have hsum : w.1 0 + w.1 1 + w.1 2 = 0 := w.2
        have h3 : w.1 0 = 0 := by
          calc w.1 0 = (1 + 1) * w.1 0 + w.1 0 := by rw [one_add_one_k k]; ring
            _ = w.1 0 + w.1 0 + w.1 0 := by ring
            _ = w.1 0 + w.1 1 + w.1 2 := by rw [h01, h12]
            _ = 0 := hsum
        apply hw0
        ext i; fin_cases i <;> simp [← h12, ← h01, h3]
      let g_tau : A4 k := MonoidAlgebra.single (permTable ⟨6, by decide⟩) 1
      let g_sig : A4 k := MonoidAlgebra.single (permTable ⟨8, by decide⟩) 1
      have htau_act (x : S2 k) : (g_tau • x).1 0 = x.1 0 ∧ (g_tau • x).1 1 = x.1 2 ∧ (g_tau • x).1 2 = x.1 1 := by
        have h0 : toS3Table (invIdx ⟨6, by decide⟩) 0 = 0 := by decide
        have h1 : toS3Table (invIdx ⟨6, by decide⟩) 1 = 2 := by decide
        have h2 : toS3Table (invIdx ⟨6, by decide⟩) 2 = 1 := by decide
        simp only [g_tau, smul_single_S2]
        refine ⟨?_, ?_, ?_⟩ <;> dsimp only [rep2Fun, LinearMap.coe_mk, AddHom.coe_mk] <;>
          rw [toS3_inv_permTable] <;> simp only [h0, h1, h2]
      have hsig_act (x : S2 k) : (g_sig • x).1 0 = x.1 1 ∧ (g_sig • x).1 1 = x.1 2 ∧ (g_sig • x).1 2 = x.1 0 := by
        have h0 : toS3Table (invIdx ⟨8, by decide⟩) 0 = 1 := by decide
        have h1 : toS3Table (invIdx ⟨8, by decide⟩) 1 = 2 := by decide
        have h2 : toS3Table (invIdx ⟨8, by decide⟩) 2 = 0 := by decide
        simp only [g_sig, smul_single_S2]
        refine ⟨?_, ?_, ?_⟩ <;> dsimp only [rep2Fun, LinearMap.coe_mk, AddHom.coe_mk] <;>
          rw [toS3_inv_permTable] <;> simp only [h0, h1, h2]
      have h_b1_mem : b1 ∈ W := by
        have extract (x : S2 k) (hx : x ∈ W) (hne : x.1 1 ≠ x.1 2) : b1 ∈ W := by
          have hnz : x.1 1 + x.1 2 ≠ 0 := by
            intro hsum; apply hne
            have := eq_neg_of_add_eq_zero_left hsum
            rwa [neg_eq_self_k k] at this
          have hmem : ((x.1 1 + x.1 2)⁻¹ • (1 : A4 k)) • (g_tau • x + x) ∈ W :=
            W.smul_mem _ (W.add_mem (W.smul_mem g_tau hx) hx)
          have heq : b1 = ((x.1 1 + x.1 2)⁻¹ • (1 : A4 k)) • (g_tau • x + x) := by
            rw [smul_assoc, one_smul]
            ext i
            obtain ⟨t0, t1, t2⟩ := htau_act x
            change b1.1 i = (x.1 1 + x.1 2)⁻¹ * ((g_tau • x).1 i + x.1 i)
            fin_cases i
            · have hadd : x.1 0 + x.1 0 = 0 := by
                calc x.1 0 + x.1 0 = (1 + 1) * x.1 0 := by ring
                  _ = 0 := by rw [one_add_one_k k, zero_mul]
              simp [b1, eS2, t0, hadd]
            · simp [b1, eS2, t1, add_comm, inv_mul_cancel₀ hnz]
            · simp [b1, eS2, t2, inv_mul_cancel₀ hnz]
          rw [heq]; exact hmem
        by_cases h12 : w.1 1 ≠ w.1 2
        · exact extract w hwW h12
        · push Not at h12
          have h01 : w.1 0 ≠ w.1 1 := fun h => hnot_all_eq ⟨h, h12⟩
          obtain ⟨_, s1, s2⟩ := hsig_act w
          exact extract (g_sig • w) (W.smul_mem g_sig hwW) (by rw [s1, s2, ← h12]; exact h01.symm)
      have hb0_mem : b0 ∈ W := by
        have hsig_b1 : g_sig • (g_sig • b1) ∈ W := W.smul_mem g_sig (W.smul_mem g_sig h_b1_mem)
        have hsum : g_sig • (g_sig • b1) + b1 = b0 := by
          ext i
          obtain ⟨s0, s1, s2⟩ := hsig_act (g_sig • b1)
          obtain ⟨u0, u1, u2⟩ := hsig_act b1
          fin_cases i
          · change (g_sig • (g_sig • b1)).1 0 + b1.1 0 = b0.1 0
            rw [s0, u1]; simp [b0, b1, eS2]
          · change (g_sig • (g_sig • b1)).1 1 + b1.1 1 = b0.1 1
            rw [s1, u2]; simp [b0, b1, eS2]
          · change (g_sig • (g_sig • b1)).1 2 + b1.1 2 = b0.1 2
            rw [s2, u0]; simp [b0, b1, eS2, one_add_one_k k]
        rw [← hsum]
        exact W.add_mem hsig_b1 h_b1_mem
      rw [eq_top_iff]
      intro v _
      have hv_eq : v = (v.1 0 • (1 : A4 k)) • b0 + (v.1 2 • (1 : A4 k)) • b1 := by
        apply (eS2 k).injective
        simp only [map_add, map_smul, smul_assoc, one_smul]
        ext i; fin_cases i <;> simp [b0, b1, eS2]
      rw [hv_eq]
      exact W.add_mem (W.smul_mem _ hb0_mem) (W.smul_mem _ h_b1_mem)
    · left
      push Not at hw
      rw [eq_bot_iff]
      intro x hx
      rw [Submodule.mem_bot]
      exact hw x hx

private noncomputable def bS2 : Module.Basis (Fin 2) k (S2 k) :=
  (Pi.basisFun k (Fin 2)).map (eS2 k).symm

private noncomputable def mat2Alg : A4 k →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  (LinearMap.toMatrixAlgEquiv (bS2 k)).toAlgHom.comp (algToEndS2 k)

private noncomputable def Phi : A4 k →ₐ[k] k × Matrix (Fin 2) (Fin 2) k :=
  AlgHom.prod (aug k) (mat2Alg k)

private lemma ker_Phi_iff (a : A4 k) :
    a ∈ RingHom.ker (Phi k).toRingHom ↔ aug k a = 0 ∧ ∀ v : S2 k, a • v = 0 := by
  rw [RingHom.mem_ker]
  change (aug k a, mat2Alg k a) = (0, 0) ↔ _
  rw [Prod.ext_iff]
  apply and_congr_right'
  dsimp only [mat2Alg]
  change (LinearMap.toMatrixAlgEquiv (bS2 k)) (algToEndS2 k a) = 0 ↔ _
  rw [map_eq_zero_iff (LinearMap.toMatrixAlgEquiv (bS2 k)) (AlgEquiv.injective _)]
  change algToEndS2 k a = 0 ↔ ∀ v : S2 k, algToEndS2 k a v = 0
  exact DFunLike.ext_iff

private def mat2Loop : ℕ → BitVec 24 → Fin 2 → Fin 2 → Bool
  | 0, _, _, _ => false
  | n + 1, a, r, c =>
    let hit := if hn : n < 24 then
      if a.getLsbD n then
        let idx3 := toS3Table (invIdx ⟨n, hn⟩) (if r = 0 then 0 else 2)
        if c = 0 then idx3 != 2 else idx3 != 0
      else false
    else false
    xor (mat2Loop n a r c) hit

private def mat2Bool (a : BitVec 24) (r c : Fin 2) : Bool := mat2Loop 24 a r c

private lemma mat2Alg_toAlg (a : BitVec 24) (r c : Fin 2) :
    mat2Alg k (toAlg k a) r c = if mat2Bool a r c then (1 : k) else 0 := by
  unfold mat2Alg mat2Bool
  change (LinearMap.toMatrixAlgEquiv (bS2 k)) (algToEndS2 k (toAlg k a)) r c = _
  rw [LinearMap.toMatrixAlgEquiv_apply]
  have hb_repr : ∀ v : S2 k, (bS2 k).repr v r = eS2 k v r := by
    intro v; simp [bS2]
  rw [hb_repr]
  change (eS2 k ((toAlg k a) • (bS2 k c))) r = _
  have hsmul : (toAlg k a) • (bS2 k c) =
      ∑ i : Fin 24, if a.getLsbD i.val then rep2Fun k (permTable i) (bS2 k c) else 0 := by
    unfold toAlg
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · exact smul_single_S2 k (permTable i) (bS2 k c)
    · simp
  rw [hsmul, map_sum, Finset.sum_apply]
  have hgen : ∀ n (hn : n ≤ 24),
      (∑ i : Fin n, eS2 k (if a.getLsbD i.val then rep2Fun k (permTable ⟨i.val, by omega⟩) (bS2 k c) else 0) r) =
      if mat2Loop n a r c then (1 : k) else 0 := by
    intro n hn
    induction n with
    | zero => simp [mat2Loop]
    | succ n ih =>
      rw [Fin.sum_univ_castSucc, mat2Loop]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hn), dif_pos (by omega)]
      by_cases ha : a.getLsbD n
      · rw [if_pos ha, if_pos ha]
        have hterm : eS2 k (rep2Fun k (permTable ⟨n, by omega⟩) (bS2 k c)) r =
            if (let idx3 := toS3Table (invIdx ⟨n, by omega⟩) (if r = 0 then 0 else 2)
              if c = 0 then idx3 != 2 else idx3 != 0) then (1 : k) else 0 := by
          have hval : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
          have hc2 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
          rcases hc2 c with rfl | rfl <;> rcases hc2 r with rfl | rfl <;>
            simp only [bS2, eS2, rep2Fun, toS3_inv_permTable, Module.Basis.map_apply,
              Pi.basisFun_apply, LinearEquiv.coe_symm_mk, LinearEquiv.coe_mk,
              LinearMap.coe_mk, AddHom.coe_mk, Subtype.coe_mk, Pi.single_apply,
              Fin.isValue, Fin.reduceEq, ite_true, ite_false, add_zero, zero_add,
              one_add_one_k k, bne_iff_ne, ne_eq, decide_eq_true_eq]
          · rcases hval (toS3Table (invIdx ⟨n, by omega⟩) 0) with h_eq | h_eq | h_eq <;> simp [h_eq]
          · rcases hval (toS3Table (invIdx ⟨n, by omega⟩) 2) with h_eq | h_eq | h_eq <;> simp [h_eq]
          · rcases hval (toS3Table (invIdx ⟨n, by omega⟩) 0) with h_eq | h_eq | h_eq <;> simp [h_eq]
          · rcases hval (toS3Table (invIdx ⟨n, by omega⟩) 2) with h_eq | h_eq | h_eq <;> simp [h_eq]
        rw [hterm]
        cases mat2Loop n a r c <;>
          cases (let idx3 := toS3Table (invIdx ⟨n, by omega⟩) (if r = 0 then 0 else 2)
            if c = 0 then idx3 != 2 else idx3 != 0) <;>
          simp [one_add_one_k k]
      · simp [ha]
  exact hgen 24 le_rfl

private lemma jacobson_le_ker_Phi :
    Ring.jacobson (A4 k) ≤ RingHom.ker (Phi k).toRingHom := by
  intro a ha
  rw [ker_Phi_iff]
  constructor
  · have h1 : Ring.jacobson (A4 k) • (⊤ : Submodule (A4 k) (S1 k)) ≤ Module.jacobson (A4 k) (S1 k) :=
      Ring.jacobson_smul_top_le (A4 k) (S1 k)
    have hsmul : a • (⟨1⟩ : S1 k) ∈ Module.jacobson (A4 k) (S1 k) :=
      h1 (Submodule.smul_mem_smul ha Submodule.mem_top)
    have : IsSimpleModule (A4 k) (S1 k) := isSimple_S1 k
    rw [IsSimpleModule.jacobson_eq_bot, Submodule.mem_bot] at hsmul
    have hval := congrArg S1.val hsmul
    rw [smul_S1_val, mul_one] at hval
    exact hval
  · intro v
    have h2 : Ring.jacobson (A4 k) • (⊤ : Submodule (A4 k) (S2 k)) ≤ Module.jacobson (A4 k) (S2 k) :=
      Ring.jacobson_smul_top_le (A4 k) (S2 k)
    have hsmul : a • v ∈ Module.jacobson (A4 k) (S2 k) :=
      h2 (Submodule.smul_mem_smul ha Submodule.mem_top)
    have : IsSimpleModule (A4 k) (S2 k) := isSimple_S2 k
    rw [IsSimpleModule.jacobson_eq_bot, Submodule.mem_bot] at hsmul
    exact hsmul

end

end SimpleModules

section StructureAndLoewy

private def e1Mask : BitVec 24 := 0x1101#24
private def e2Mask : BitVec 24 := 0x145#24
private def e3Mask : BitVec 24 := 0x1045#24
private def sigE2Mask : BitVec 24 := 0x5140#24
private def sigE3Mask : BitVec 24 := 0x4141#24
private def v1Mask : BitVec 24 := 0x81#24
private def v2Mask : BitVec 24 := 0x10001#24
private def nvMask : BitVec 24 := 0x810081#24
private def zMask  : BitVec 24 := 0x5145#24
private def x23Mask : BitVec 24 := 0x5104#24
private def x32Mask : BitVec 24 := 0x5140#24

private def top5Vec : Vector (BitVec 24) 5 := #v[e1Mask, e2Mask, e3Mask, sigE2Mask, sigE3Mask]
private def j19Vec : Vector (BitVec 24) 19 := #v[
  0x81#24,
  0x2004#24,
  0x42#24,
  0x8100#24,
  0x1008#24,
  0x4200#24,
  0x10001#24,
  0x404#24,
  0x20040#24,
  0x110#24,
  0x1800#24,
  0x4020#24,
  0x810081#24,
  0x202404#24,
  0x420042#24,
  0x88110#24,
  0x101808#24,
  0x44220#24,
  0x5145#24
]
private def tjVec : Vector (BitVec 24) 24 := #v[
  0x1101#24,
  0x145#24,
  0x1045#24,
  0x5140#24,
  0x4141#24,
  0x81#24,
  0x2004#24,
  0x42#24,
  0x8100#24,
  0x1008#24,
  0x4200#24,
  0x10001#24,
  0x404#24,
  0x20040#24,
  0x110#24,
  0x1800#24,
  0x4020#24,
  0x810081#24,
  0x202404#24,
  0x420042#24,
  0x88110#24,
  0x101808#24,
  0x44220#24,
  0x5145#24
]
private def tjCoords : Vector (BitVec 24) 24 := #v[
  0x7#24,
  0x800093#24,
  0x80000f#24,
  0x21f#24,
  0x4019#24,
  0x81001d#24,
  0x800013#24,
  0x27#24,
  0x19#24,
  0x80041d#24,
  0x80100f#24,
  0x801f#24,
  0x1f#24,
  0x80004f#24,
  0x80001d#24,
  0x119#24,
  0x807#24,
  0x802013#24,
  0xc1041d#24,
  0x104119#24,
  0x20821f#24,
  0x84104f#24,
  0x882093#24,
  0x20827#24
]
private def uVec : Vector (BitVec 24) 8 := #v[0x1101#24, 0x5145#24, 0x101191#24, 0x91109#24, 0x999999#24, 0x1455d7#24, 0x49716d#24, 0xffffff#24]
private def pVec : Vector (BitVec 24) 8 := #v[0x145#24, 0x5140#24, 0x5d7#24, 0x492145#24, 0x485168#24, 0x3aeba#24, 0xeba5d7#24, 0x5edb7a#24]
private def qVec : Vector (BitVec 24) 8 := #v[0x5104#24, 0x1045#24, 0x145514#24, 0x8712c#24, 0x41304d#24, 0xff0c30#24, 0x3cff3c#24, 0xf33ccf#24]
private def upqVec : Vector (BitVec 24) 24 := #v[
  0x1101#24,
  0x5145#24,
  0x101191#24,
  0x91109#24,
  0x999999#24,
  0x1455d7#24,
  0x49716d#24,
  0xffffff#24,
  0x145#24,
  0x5140#24,
  0x5d7#24,
  0x492145#24,
  0x485168#24,
  0x3aeba#24,
  0xeba5d7#24,
  0x5edb7a#24,
  0x5104#24,
  0x1045#24,
  0x145514#24,
  0x8712c#24,
  0x41304d#24,
  0xff0c30#24,
  0x3cff3c#24,
  0xf33ccf#24
]
private def upqCoords : Vector (BitVec 24) 24 := #v[
  0x20101#24,
  0xab0527#24,
  0x20303#24,
  0x91b09#24,
  0xabae05#24,
  0x9124b#24,
  0x30103#24,
  0xae0505#24,
  0x30201#24,
  0x4d3eff#24,
  0xaeab27#24,
  0x4d731d#24,
  0x10301#24,
  0x121b4b#24,
  0x10203#24,
  0x733e1d#24,
  0x120909#24,
  0x734dff#24,
  0x5ae27#24,
  0x1b1209#24,
  0x5ab05#24,
  0x3e73ff#24,
  0x1b094b#24,
  0x3e4d1d#24
]

private def expandMask (B : Vector (BitVec 24) 24) (c : BitVec 24) : BitVec 24 :=
  xorLoop 24 fun m => if hm : m < 24 then if c.getLsbD m then B.get ⟨m, hm⟩ else 0#24 else 0#24

private def expand8 (B : Vector (BitVec 24) 8) (c : BitVec 8) : BitVec 24 :=
  xorLoop 8 fun m => if hm : m < 8 then if c.getLsbD m then B.get ⟨m, hm⟩ else 0#24 else 0#24

private lemma expandMask_tj (i : Fin 24) : 1#24 <<< i.val = expandMask tjVec (tjCoords.get i) := by
  revert i; decide

private lemma expandMask_upq (i : Fin 24) : 1#24 <<< i.val = expandMask upqVec (upqCoords.get i) := by
  revert i; decide

private lemma j19_in_span_facts :
    (∀ t : Fin 6, j19Vec.get ⟨t.val, by omega⟩ = mul24 (1#24 <<< (#v[0, 2, 6, 8, 12, 14].get t : Fin 24).val) v1Mask) ∧
    (∀ t : Fin 6, j19Vec.get ⟨t.val + 6, by omega⟩ = mul24 (1#24 <<< (#v[0, 2, 6, 8, 12, 14].get t : Fin 24).val) v2Mask) ∧
    (∀ t : Fin 6, j19Vec.get ⟨t.val + 12, by omega⟩ = mul24 (mul24 (1#24 <<< (#v[0, 2, 6, 8, 12, 14].get t : Fin 24).val) v1Mask) v2Mask) ∧
    j19Vec.get ⟨18, by decide⟩ = zMask := by
  decide

private lemma idemp_facts :
    mul24 e1Mask e1Mask = e1Mask ∧ mul24 e2Mask e2Mask = e2Mask ∧ mul24 e3Mask e3Mask = e3Mask ∧
    (e1Mask ^^^ e2Mask ^^^ e3Mask) = 1#24 ∧
    mul24 e1Mask e2Mask = 0#24 ∧ mul24 e2Mask e1Mask = 0#24 ∧
    mul24 e1Mask e3Mask = 0#24 ∧ mul24 e3Mask e1Mask = 0#24 ∧
    mul24 e2Mask e3Mask = 0#24 ∧ mul24 e3Mask e2Mask = 0#24 ∧
    mul24 x23Mask x32Mask = e2Mask ∧ mul24 x32Mask x23Mask = e3Mask ∧
    mul24 e2Mask x23Mask = x23Mask ∧ mul24 x23Mask e3Mask = x23Mask ∧
    mul24 e3Mask x32Mask = x32Mask ∧ mul24 x32Mask e2Mask = x32Mask := by
  decide

private lemma upq_idemp_facts :
    (∀ i : Fin 8, mul24 (uVec.get i) e1Mask = uVec.get i) ∧
    (∀ i : Fin 8, mul24 (pVec.get i) e2Mask = pVec.get i) ∧
    (∀ i : Fin 8, mul24 (qVec.get i) e3Mask = qVec.get i) ∧
    (∀ i : Fin 8, mul24 (pVec.get i) x23Mask = qVec.get i) := by
  decide

private def uTauTbl : Vector (BitVec 8) 8 := #v[0x3#8, 0x2#8, 0x24#8, 0xfc#8, 0x90#8, 0x20#8, 0xe0#8, 0x80#8]
private def uC4Tbl  : Vector (BitVec 8) 8 := #v[0xff#8, 0xe2#8, 0xfc#8, 0xd8#8, 0x90#8, 0xe0#8, 0xc0#8, 0x80#8]
private def uV1Tbl  : Vector (BitVec 8) 8 := #v[0x4#8, 0x20#8, 0x0#8, 0x10#8, 0x0#8, 0x0#8, 0x80#8, 0x0#8]
private def uV2Tbl  : Vector (BitVec 8) 8 := #v[0x8#8, 0x40#8, 0x10#8, 0x0#8, 0x0#8, 0x80#8, 0x0#8, 0x0#8]
private def uZTbl   : Vector (BitVec 8) 8 := #v[0x2#8, 0x0#8, 0x80#8, 0x80#8, 0x80#8, 0x0#8, 0x0#8, 0x0#8]

private def pTauTbl : Vector (BitVec 8) 8 := #v[0x1#8, 0x3#8, 0x4#8, 0x4c#8, 0x70#8, 0x20#8, 0x40#8, 0xc0#8]
private def pC4Tbl  : Vector (BitVec 8) 8 := #v[0x3e#8, 0x4d#8, 0x3c#8, 0x90#8, 0x48#8, 0xa0#8, 0x80#8, 0x40#8]
private def pV1Tbl  : Vector (BitVec 8) 8 := #v[0x4#8, 0xac#8, 0x0#8, 0x40#8, 0x80#8, 0x40#8, 0x0#8, 0x0#8]
private def pV2Tbl  : Vector (BitVec 8) 8 := #v[0x8#8, 0x10#8, 0x40#8, 0x0#8, 0x0#8, 0xc0#8, 0x0#8, 0x0#8]
private def pZTbl   : Vector (BitVec 8) 8 := #v[0x0#8, 0x0#8, 0x0#8, 0x20#8, 0x20#8, 0x0#8, 0x0#8, 0x0#8]

private lemma u_action_facts :
    (∀ i : Fin 8, mul24 (1#24 <<< 6) (uVec.get i) = expand8 uVec (uTauTbl.get i)) ∧
    (∀ i : Fin 8, mul24 (1#24 <<< 9) (uVec.get i) = expand8 uVec (uC4Tbl.get i)) ∧
    (∀ i : Fin 8, mul24 v1Mask (uVec.get i) = expand8 uVec (uV1Tbl.get i)) ∧
    (∀ i : Fin 8, mul24 v2Mask (uVec.get i) = expand8 uVec (uV2Tbl.get i)) ∧
    (∀ i : Fin 8, mul24 zMask (uVec.get i) = expand8 uVec (uZTbl.get i)) := by
  decide

private lemma p_action_facts :
    (∀ i : Fin 8, mul24 (1#24 <<< 6) (pVec.get i) = expand8 pVec (pTauTbl.get i)) ∧
    (∀ i : Fin 8, mul24 (1#24 <<< 9) (pVec.get i) = expand8 pVec (pC4Tbl.get i)) ∧
    (∀ i : Fin 8, mul24 v1Mask (pVec.get i) = expand8 pVec (pV1Tbl.get i)) ∧
    (∀ i : Fin 8, mul24 v2Mask (pVec.get i) = expand8 pVec (pV2Tbl.get i)) ∧
    (∀ i : Fin 8, mul24 zMask (pVec.get i) = expand8 pVec (pZTbl.get i)) := by
  decide

private lemma phi_ker_and_top5_bool :
    dot24 0xffffff#24 v1Mask = false ∧ dot24 0xffffff#24 v2Mask = false ∧ dot24 0xffffff#24 zMask = false ∧
    (∀ r c : Fin 2, mat2Bool v1Mask r c = false ∧ mat2Bool v2Mask r c = false ∧ mat2Bool zMask r c = false) ∧
    dot24 0xffffff#24 e1Mask = true ∧ dot24 0xffffff#24 e2Mask = false ∧ dot24 0xffffff#24 e3Mask = false ∧
    dot24 0xffffff#24 sigE2Mask = false ∧ dot24 0xffffff#24 sigE3Mask = false ∧
    (∀ r c : Fin 2, mat2Bool e1Mask r c = false) ∧
    mat2Bool e2Mask 0 0 = false ∧ mat2Bool e2Mask 0 1 = false ∧ mat2Bool e2Mask 1 0 = false ∧ mat2Bool e2Mask 1 1 = true ∧
    mat2Bool e3Mask 0 0 = true ∧ mat2Bool e3Mask 0 1 = false ∧ mat2Bool e3Mask 1 0 = false ∧ mat2Bool e3Mask 1 1 = false ∧
    mat2Bool sigE2Mask 0 0 = false ∧ mat2Bool sigE2Mask 0 1 = true ∧ mat2Bool sigE2Mask 1 0 = false ∧ mat2Bool sigE2Mask 1 1 = false ∧
    mat2Bool sigE3Mask 0 0 = true ∧ mat2Bool sigE3Mask 0 1 = false ∧ mat2Bool sigE3Mask 1 0 = true ∧ mat2Bool sigE3Mask 1 1 = false := by
  decide

section
variable (k : Type*) [Field k] [CharP k 2]

private lemma toAlg_expandMask (B : Vector (BitVec 24) 24) (c : BitVec 24) :
    toAlg k (expandMask B c) = ∑ m : Fin 24, if c.getLsbD m.val then toAlg k (B.get m) else 0 := by
  unfold expandMask
  rw [toAlg_xorLoop k 24 le_rfl]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [dif_pos m.isLt]
  split_ifs
  · rfl
  · exact toAlg_zero k

private lemma toAlg_expand8 (B : Vector (BitVec 24) 8) (c : BitVec 8) :
    toAlg k (expand8 B c) = ∑ m : Fin 8, if c.getLsbD m.val then toAlg k (B.get m) else 0 := by
  unfold expand8
  rw [toAlg_xorLoop k 8 (by decide)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [dif_pos m.isLt]
  split_ifs
  · rfl
  · exact toAlg_zero k

private lemma Phi_top5_linIndep (c : Fin 5 → k)
    (h : ∑ m : Fin 5, c m • Phi k (toAlg k (top5Vec.get m)) = 0) : ∀ m : Fin 5, c m = 0 := by
  have hfacts := phi_ker_and_top5_bool
  have haug : ∀ m : Fin 5, aug k (toAlg k (top5Vec.get m)) = if m = 0 then 1 else 0 := by
    intro m; fin_cases m <;> simp [top5Vec, aug_toAlg, dotAlg_toAlg, hfacts]
  have hmat : ∀ m : Fin 5, ∀ r c' : Fin 2,
      mat2Alg k (toAlg k (top5Vec.get m)) r c' =
        match m, r, c' with
        | 1, 1, 1 => 1 | 2, 0, 0 => 1 | 3, 0, 1 => 1 | 4, 0, 0 => 1 | 4, 1, 0 => 1
        | _, _, _ => 0 := by
    intro m r c'
    fin_cases m <;> fin_cases r <;> fin_cases c' <;>
      simp [top5Vec, mat2Alg_toAlg, hfacts]
  have hfst : c 0 = 0 := by
    have := congrArg Prod.fst h
    simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero, Phi, AlgHom.prod_apply, smul_eq_mul,
      Fin.sum_univ_five, haug] at this
    simpa using this
  have hsnd (r c' : Fin 2) : (∑ m : Fin 5, c m * mat2Alg k (toAlg k (top5Vec.get m)) r c') = 0 := by
    have := congrArg (fun p : k × Matrix (Fin 2) (Fin 2) k => p.2 r c') h
    change (∑ m : Fin 5, c m • mat2Alg k (toAlg k (top5Vec.get m))) r c' = 0 at this
    simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using this
  have hc1 : c 1 = 0 := by simpa [Fin.sum_univ_five, hmat] using hsnd 1 1
  have hc3 : c 3 = 0 := by simpa [Fin.sum_univ_five, hmat] using hsnd 0 1
  have hc4 : c 4 = 0 := by simpa [Fin.sum_univ_five, hmat] using hsnd 1 0
  have hc2 : c 2 = 0 := by
    have h00 := hsnd 0 0
    simp [Fin.sum_univ_five, hmat, hc4] at h00
    exact h00
  intro m; fin_cases m <;> assumption

private lemma ker_Phi_eq_span :
    RingHom.ker (Phi k).toRingHom = Ideal.span {toAlg k v1Mask, toAlg k v2Mask, toAlg k zMask} := by
  let Jspan : Ideal (A4 k) := Ideal.span {toAlg k v1Mask, toAlg k v2Mask, toAlg k zMask}
  have hfacts := phi_ker_and_top5_bool
  have hv1 : toAlg k v1Mask ∈ RingHom.ker (Phi k).toRingHom := by
    rw [RingHom.mem_ker]; apply Prod.ext
    · simp [Phi, aug_toAlg, dotAlg_toAlg, hfacts]
    · ext r c; simp [Phi, mat2Alg_toAlg, hfacts]
  have hv2 : toAlg k v2Mask ∈ RingHom.ker (Phi k).toRingHom := by
    rw [RingHom.mem_ker]; apply Prod.ext
    · simp [Phi, aug_toAlg, dotAlg_toAlg, hfacts]
    · ext r c; simp [Phi, mat2Alg_toAlg, hfacts]
  have hz : toAlg k zMask ∈ RingHom.ker (Phi k).toRingHom := by
    rw [RingHom.mem_ker]; apply Prod.ext
    · simp [Phi, aug_toAlg, dotAlg_toAlg, hfacts]
    · ext r c; simp [Phi, mat2Alg_toAlg, hfacts]
  have hle : Jspan ≤ RingHom.ker (Phi k).toRingHom := by
    rw [Ideal.span_le]
    intro x hx
    rcases hx with hx1 | hx2 | hx3
    · rw [hx1]; exact hv1
    · rw [hx2]; exact hv2
    · rw [hx3]; exact hz
  refine le_antisymm ?_ hle
  intro x hx
  have hj19_mem : ∀ m : Fin 19, toAlg k (j19Vec.get m) ∈ Jspan := by
    intro m
    have hjf := j19_in_span_facts
    by_cases hm6 : m.val < 6
    · have hm' := hjf.1 ⟨m.val, hm6⟩
      have hget : j19Vec.get m = j19Vec.get ⟨m.val, by omega⟩ := rfl
      rw [hget, hm', toAlg_mul]
      exact Ideal.mul_mem_left Jspan _ (Ideal.subset_span (by simp))
    · by_cases hm12 : m.val < 12
      · have ht6 : m.val - 6 < 6 := by omega
        have hm' := hjf.2.1 ⟨m.val - 6, ht6⟩
        have hlt19 : m.val - 6 + 6 < 19 := by omega
        have hidx : (⟨m.val - 6 + 6, hlt19⟩ : Fin 19) = m :=
          Fin.ext (by dsimp only; omega)
        rw [← hidx, hm', toAlg_mul]
        exact Ideal.mul_mem_left Jspan _ (Ideal.subset_span (by simp))
      · by_cases hm18 : m.val = 18
        · have hidx : (⟨18, by decide⟩ : Fin 19) = m := Fin.ext (by dsimp only; exact hm18.symm)
          rw [← hidx, hjf.2.2.2]
          exact Ideal.subset_span (by simp)
        · have hm19 := m.isLt
          have ht12 : m.val - 12 < 6 := by omega
          have hm' := hjf.2.2.1 ⟨m.val - 12, ht12⟩
          have hlt19 : m.val - 12 + 12 < 19 := by omega
          have hidx : (⟨m.val - 12 + 12, hlt19⟩ : Fin 19) = m :=
            Fin.ext (by dsimp only; omega)
          rw [← hidx, hm', toAlg_mul, toAlg_mul]
          exact Ideal.mul_mem_left Jspan _ (Ideal.subset_span (by simp))
  -- Expand x in tjVec
  have hx_exp : x = ∑ m : Fin 24, (∑ i : Fin 24, if (tjCoords.get i).getLsbD m.val then x.coeff (permTable i) else 0) •
      toAlg k (tjVec.get m) := by
    conv_lhs => rw [alg_eq_sum_toAlg k x]
    have h1 : ∀ i : Fin 24, toAlg k (1#24 <<< i.val) =
        ∑ m : Fin 24, if (tjCoords.get i).getLsbD m.val then toAlg k (tjVec.get m) else 0 := by
      intro i; rw [expandMask_tj i, toAlg_expandMask]
    simp_rw [h1, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  let d : Fin 24 → k := fun m => ∑ i : Fin 24, if (tjCoords.get i).getLsbD m.val then x.coeff (permTable i) else 0
  have hd_eq : x = ∑ m : Fin 24, d m • toAlg k (tjVec.get m) := hx_exp
  have ht_tj : ∀ m : Fin 5, tjVec.get (Fin.castAdd 19 m) = top5Vec.get m := by decide
  have hj_tj : ∀ m : Fin 19, tjVec.get (Fin.natAdd 5 m) = j19Vec.get m := by decide
  have split24 : (∑ m : Fin 24, d m • toAlg k (tjVec.get m)) =
      (∑ m : Fin 5, d (Fin.castAdd 19 m) • toAlg k (top5Vec.get m)) +
      (∑ m : Fin 19, d (Fin.natAdd 5 m) • toAlg k (j19Vec.get m)) := by
    rw [Fin.sum_univ_add (a := 5) (b := 19)]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun m _ => ?_) (Finset.sum_congr rfl fun m _ => ?_)
    · rw [ht_tj m]
    · rw [hj_tj m]
  rw [split24] at hd_eq
  have hj_ker : ∀ m : Fin 19, toAlg k (j19Vec.get m) ∈ RingHom.ker (Phi k).toRingHom :=
    fun m => hle (hj19_mem m)
  have hphi0 : ∑ m : Fin 5, d (Fin.castAdd 19 m) • Phi k (toAlg k (top5Vec.get m)) = 0 := by
    have hpx := RingHom.mem_ker.mp hx
    rw [hd_eq, map_add, map_sum, map_sum] at hpx
    have hsum0 : (∑ m : Fin 19, (Phi k).toRingHom (d (Fin.natAdd 5 m) • toAlg k (j19Vec.get m))) = 0 :=
      Finset.sum_eq_zero fun m _ => by
        have hm0 : Phi k (toAlg k (j19Vec.get m)) = 0 := RingHom.mem_ker.mp (hj_ker m)
        change Phi k (d (Fin.natAdd 5 m) • toAlg k (j19Vec.get m)) = 0
        rw [map_smul, hm0, smul_zero]
    rw [hsum0, add_zero] at hpx
    change ∑ m : Fin 5, Phi k (d (Fin.castAdd 19 m) • toAlg k (top5Vec.get m)) = 0 at hpx
    simp_rw [map_smul] at hpx
    exact hpx
  have hd0 := Phi_top5_linIndep k (fun m => d (Fin.castAdd 19 m)) hphi0
  rw [hd_eq]
  have htop0 : (∑ m : Fin 5, d (Fin.castAdd 19 m) • toAlg k (top5Vec.get m)) = 0 :=
    Finset.sum_eq_zero fun m _ => by rw [hd0 m, zero_smul]
  rw [htop0, zero_add]
  refine Jspan.sum_mem fun m _ => ?_
  rw [← smul_one_mul (d (Fin.natAdd 5 m)) (toAlg k (j19Vec.get m))]
  exact Jspan.mul_mem_left _ (hj19_mem m)

-- Idempotents and P1, P2, P3
private noncomputable def pSub (e : A4 k) : Submodule (A4 k) (A4 k) where
  carrier := { x | x * e = x }
  zero_mem' := zero_mul e
  add_mem' {x y} hx hy := by
    change x * e = x at hx; change y * e = y at hy
    change (x + y) * e = x + y
    rw [add_mul, hx, hy]
  smul_mem' a x hx := by
    change x * e = x at hx
    change (a * x) * e = a * x
    rw [mul_assoc, hx]

private abbrev P1 := ↥(pSub k (toAlg k e1Mask))
private abbrev P2 := ↥(pSub k (toAlg k e2Mask))
private abbrev P3 := ↥(pSub k (toAlg k e3Mask))

private lemma e_idem_alg :
    let E1 := toAlg k e1Mask; let E2 := toAlg k e2Mask; let E3 := toAlg k e3Mask
    let X23 := toAlg k x23Mask; let X32 := toAlg k x32Mask
    E1 * E1 = E1 ∧ E2 * E2 = E2 ∧ E3 * E3 = E3 ∧ E1 + E2 + E3 = 1 ∧
    E1 * E2 = 0 ∧ E2 * E1 = 0 ∧ E1 * E3 = 0 ∧ E3 * E1 = 0 ∧ E2 * E3 = 0 ∧ E3 * E2 = 0 ∧
    X23 * X32 = E2 ∧ X32 * X23 = E3 ∧ E2 * X23 = X23 ∧ X23 * E3 = X23 ∧
    E3 * X32 = X32 ∧ X32 * E2 = X32 := by
  rcases idemp_facts with ⟨h1, h2, h3, hsum, h12, h21, h13, h31, h23, h32, hx23, hx32, he2x, hx23e, he3x, hx32e⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [← toAlg_mul, ← toAlg_xor, ← toAlg_one, ← toAlg_zero k,
      h1, h2, h3, hsum, h12, h21, h13, h31, h23, h32, hx23, hx32, he2x, hx23e, he3x, hx32e]

private noncomputable def equivProd : A4 k ≃ₗ[A4 k] P1 k × P2 k × P3 k where
  toFun x :=
    (⟨x * toAlg k e1Mask, by change (x * _) * _ = _; rw [mul_assoc, (e_idem_alg k).1]⟩,
     ⟨x * toAlg k e2Mask, by change (x * _) * _ = _; rw [mul_assoc, (e_idem_alg k).2.1]⟩,
     ⟨x * toAlg k e3Mask, by change (x * _) * _ = _; rw [mul_assoc, (e_idem_alg k).2.2.1]⟩)
  invFun p := p.1.1 + p.2.1.1 + p.2.2.1
  left_inv x := by
    dsimp only
    rw [← mul_add, ← mul_add, (e_idem_alg k).2.2.2.1, mul_one]
  right_inv p := by
    rcases p with ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩, ⟨x3, hx3⟩⟩
    change x1 * _ = x1 at hx1; change x2 * _ = x2 at hx2; change x3 * _ = x3 at hx3
    have h := e_idem_alg k
    ext <;> dsimp only <;> simp only [add_mul, mul_assoc, hx1, hx2, hx3]
    · rw [← hx2, mul_assoc, h.2.2.2.2.2.1, mul_zero, ← hx3, mul_assoc, h.2.2.2.2.2.2.2.1, mul_zero, add_zero, add_zero]
    · rw [← hx1, mul_assoc, h.2.2.2.2.1, mul_zero, zero_add, ← hx3, mul_assoc, h.2.2.2.2.2.2.2.2.2.1, mul_zero, add_zero]
    · rw [← hx1, mul_assoc, h.2.2.2.2.2.2.1, mul_zero, ← hx2, mul_assoc, h.2.2.2.2.2.2.2.2.1, mul_zero, zero_add, zero_add]
  map_add' x y := by ext <;> simp [add_mul]
  map_smul' a x := by ext <;> simp [smul_eq_mul, mul_assoc]

private noncomputable def equivP2P3 : P2 k ≃ₗ[A4 k] P3 k where
  toFun x := ⟨x.1 * toAlg k x23Mask, by change (x.1 * _) * _ = _; rw [mul_assoc, (e_idem_alg k).2.2.2.2.2.2.2.2.2.2.2.2.2.1]⟩
  invFun y := ⟨y.1 * toAlg k x32Mask, by change (y.1 * _) * _ = _; rw [mul_assoc, (e_idem_alg k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]⟩
  left_inv x := by
    apply Subtype.ext; dsimp only
    have hx : x.1 * toAlg k e2Mask = x.1 := x.2
    rw [mul_assoc, (e_idem_alg k).2.2.2.2.2.2.2.2.2.2.1, hx]
  right_inv y := by
    apply Subtype.ext; dsimp only
    have hy : y.1 * toAlg k e3Mask = y.1 := y.2
    rw [mul_assoc, (e_idem_alg k).2.2.2.2.2.2.2.2.2.2.2.1, hy]
  map_add' x y := Subtype.ext (add_mul x.1 y.1 _)
  map_smul' a x := Subtype.ext (mul_assoc a x.1 _)

private noncomputable def equivDecomp : A4 k ≃ₗ[A4 k] P1 k × P2 k × P2 k :=
  (equivProd k).trans (LinearEquiv.prodCongr (LinearEquiv.refl _ _)
    (LinearEquiv.prodCongr (LinearEquiv.refl _ _) (equivP2P3 k).symm))

private lemma projective_of_retract {A P : Type*} [Ring A] [AddCommGroup P] [Module A P]
    (i : P →ₗ[A] A) (p : A →ₗ[A] P) (h : p.comp i = LinearMap.id) :
    Module.Projective A P :=
  Module.Projective.of_lifting_property'' fun f hf => by
    obtain ⟨g, hg⟩ := Module.projective_lifting_property f p hf
    exact ⟨g.comp i, by rw [← LinearMap.comp_assoc, hg, h]⟩

private lemma proj_P1 : Module.Projective (A4 k) (P1 k) :=
  projective_of_retract
    ((equivProd k).symm.toLinearMap.comp (LinearMap.inl _ _ _))
    ((LinearMap.fst _ _ _).comp (equivProd k).toLinearMap)
    (by ext x; simp)

private lemma proj_P2 : Module.Projective (A4 k) (P2 k) :=
  projective_of_retract
    ((equivProd k).symm.toLinearMap.comp ((LinearMap.inr _ _ _).comp (LinearMap.inl _ _ _)))
    (((LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _)).comp (equivProd k).toLinearMap)
    (by ext x; simp)

-- Bases of P1, P2, P3 and finrank = 8
private noncomputable def uP1 (i : Fin 8) : P1 k :=
  ⟨toAlg k (uVec.get i), by change _ * _ = _; rw [← toAlg_mul, upq_idemp_facts.1 i]⟩

private noncomputable def pP2 (i : Fin 8) : P2 k :=
  ⟨toAlg k (pVec.get i), by change _ * _ = _; rw [← toAlg_mul, upq_idemp_facts.2.1 i]⟩

private noncomputable def qP3 (i : Fin 8) : P3 k :=
  ⟨toAlg k (qVec.get i), by change _ * _ = _; rw [← toAlg_mul, upq_idemp_facts.2.2.1 i]⟩

private lemma upq_span_submodules :
    Submodule.span k (Set.range (uP1 k)) = ⊤ ∧
    Submodule.span k (Set.range (pP2 k)) = ⊤ ∧
    Submodule.span k (Set.range (qP3 k)) = ⊤ := by
  have hexp (x : A4 k) : ∃ (c1 c2 c3 : Fin 8 → k),
      x = (∑ i : Fin 8, c1 i • (uP1 k i).1) + (∑ i : Fin 8, c2 i • (pP2 k i).1) +
          (∑ i : Fin 8, c3 i • (qP3 k i).1) := by
    let d : Fin 24 → k := fun m => ∑ i : Fin 24, if (upqCoords.get i).getLsbD m.val then x.coeff (permTable i) else 0
    refine ⟨fun i => d (Fin.castAdd 16 i), fun i => d (Fin.natAdd 8 (Fin.castAdd 8 i)), fun i => d (Fin.natAdd 8 (Fin.natAdd 8 i)), ?_⟩
    have hx : x = ∑ m : Fin 24, d m • toAlg k (upqVec.get m) := by
      conv_lhs => rw [alg_eq_sum_toAlg k x]
      have h1 : ∀ i : Fin 24, toAlg k (1#24 <<< i.val) =
          ∑ m : Fin 24, if (upqCoords.get i).getLsbD m.val then toAlg k (upqVec.get m) else 0 := by
        intro i; rw [expandMask_upq i, toAlg_expandMask]
      simp_rw [h1, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    rw [hx, Fin.sum_univ_add (a := 8) (b := 16), Fin.sum_univ_add (a := 8) (b := 8), ← add_assoc]
    have hu : ∀ i : Fin 8, upqVec.get (Fin.castAdd 16 i) = uVec.get i := by decide
    have hp : ∀ i : Fin 8, upqVec.get (Fin.natAdd 8 (Fin.castAdd 8 i)) = pVec.get i := by decide
    have hq : ∀ i : Fin 8, upqVec.get (Fin.natAdd 8 (Fin.natAdd 8 i)) = qVec.get i := by decide
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · exact Finset.sum_congr rfl fun i _ => by rw [hu i]; rfl
    · exact Finset.sum_congr rfl fun i _ => by rw [hp i]; rfl
    · exact Finset.sum_congr rfl fun i _ => by rw [hq i]; rfl
  have h1 : Submodule.span k (Set.range (uP1 k)) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨x, hx⟩ _
    obtain ⟨c1, c2, c3, hdec⟩ := hexp x
    have hx' : x * toAlg k e1Mask = x := hx
    have hmul : x = ∑ i : Fin 8, c1 i • (uP1 k i).1 := by
      calc x = x * toAlg k e1Mask := hx'.symm
        _ = (∑ i, c1 i • (uP1 k i).1) * toAlg k e1Mask +
            (∑ i, c2 i • (pP2 k i).1) * toAlg k e1Mask +
            (∑ i, c3 i • (qP3 k i).1) * toAlg k e1Mask := by rw [hdec, add_mul, add_mul]
        _ = (∑ i, c1 i • (uP1 k i).1) + 0 + 0 := by
          congr 1
          · congr 1
            · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [smul_mul_assoc, (uP1 k i).2]
            · rw [Finset.sum_mul, Finset.sum_eq_zero]; intro i _
              rw [smul_mul_assoc, ← (pP2 k i).2, mul_assoc, (e_idem_alg k).2.2.2.2.2.1, mul_zero, smul_zero]
          · rw [Finset.sum_mul, Finset.sum_eq_zero]; intro i _
            rw [smul_mul_assoc, ← (qP3 k i).2, mul_assoc, (e_idem_alg k).2.2.2.2.2.2.2.1, mul_zero, smul_zero]
        _ = ∑ i, c1 i • (uP1 k i).1 := by simp
    have hmem : (⟨x, hx⟩ : P1 k) = ∑ i : Fin 8, c1 i • uP1 k i := Subtype.ext hmul
    rw [hmem]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h2 : Submodule.span k (Set.range (pP2 k)) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨x, hx⟩ _
    obtain ⟨c1, c2, c3, hdec⟩ := hexp x
    have hx' : x * toAlg k e2Mask = x := hx
    have hmul : x = ∑ i : Fin 8, c2 i • (pP2 k i).1 := by
      calc x = x * toAlg k e2Mask := hx'.symm
        _ = (∑ i, c1 i • (uP1 k i).1) * toAlg k e2Mask +
            (∑ i, c2 i • (pP2 k i).1) * toAlg k e2Mask +
            (∑ i, c3 i • (qP3 k i).1) * toAlg k e2Mask := by rw [hdec, add_mul, add_mul]
        _ = 0 + (∑ i, c2 i • (pP2 k i).1) + 0 := by
          congr 1
          · congr 1
            · rw [Finset.sum_mul, Finset.sum_eq_zero]; intro i _
              rw [smul_mul_assoc, ← (uP1 k i).2, mul_assoc, (e_idem_alg k).2.2.2.2.1, mul_zero, smul_zero]
            · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
              rw [smul_mul_assoc, (pP2 k i).2]
          · rw [Finset.sum_mul, Finset.sum_eq_zero]; intro i _
            rw [smul_mul_assoc, ← (qP3 k i).2, mul_assoc, (e_idem_alg k).2.2.2.2.2.2.2.2.2.1, mul_zero, smul_zero]
        _ = ∑ i, c2 i • (pP2 k i).1 := by simp
    have hmem : (⟨x, hx⟩ : P2 k) = ∑ i : Fin 8, c2 i • pP2 k i := Subtype.ext hmul
    rw [hmem]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h3 : Submodule.span k (Set.range (qP3 k)) = ⊤ := by
    rw [eq_top_iff]; rintro ⟨x, hx⟩ _
    obtain ⟨c1, c2, c3, hdec⟩ := hexp x
    have hx' : x * toAlg k e3Mask = x := hx
    have hmul : x = ∑ i : Fin 8, c3 i • (qP3 k i).1 := by
      calc x = x * toAlg k e3Mask := hx'.symm
        _ = (∑ i, c1 i • (uP1 k i).1) * toAlg k e3Mask +
            (∑ i, c2 i • (pP2 k i).1) * toAlg k e3Mask +
            (∑ i, c3 i • (qP3 k i).1) * toAlg k e3Mask := by rw [hdec, add_mul, add_mul]
        _ = 0 + 0 + (∑ i, c3 i • (qP3 k i).1) := by
          congr 1
          · congr 1
            · rw [Finset.sum_mul, Finset.sum_eq_zero]; intro i _
              rw [smul_mul_assoc, ← (uP1 k i).2, mul_assoc, (e_idem_alg k).2.2.2.2.2.2.1, mul_zero, smul_zero]
            · rw [Finset.sum_mul, Finset.sum_eq_zero]; intro i _
              rw [smul_mul_assoc, ← (pP2 k i).2, mul_assoc, (e_idem_alg k).2.2.2.2.2.2.2.2.1, mul_zero, smul_zero]
          · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
            rw [smul_mul_assoc, (qP3 k i).2]
        _ = ∑ i, c3 i • (qP3 k i).1 := by simp
    have hmem : (⟨x, hx⟩ : P3 k) = ∑ i : Fin 8, c3 i • qP3 k i := Subtype.ext hmul
    rw [hmem]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  exact ⟨h1, h2, h3⟩

omit [CharP k 2] in
private lemma finrank_le_of_span_fin8 {P : Type*} [AddCommGroup P] [Module k P]
    (f : Fin 8 → P) (hf : Submodule.span k (Set.range f) = ⊤) : Module.finrank k P ≤ 8 := by
  classical
  have hs : Set.range f = ↑(Finset.univ.image f) := by ext; simp
  have hcard : Module.finrank k (Submodule.span k (↑(Finset.univ.image f) : Set P)) ≤ (Finset.univ.image f).card :=
    finrank_span_finset_le_card _
  rw [← hs, hf, finrank_top] at hcard
  exact hcard.trans (Finset.card_image_le.trans (by simp))

private lemma finrank_P123 :
    Module.finrank k (P1 k) = 8 ∧ Module.finrank k (P2 k) = 8 ∧ Module.finrank k (P3 k) = 8 := by
  have hsp := upq_span_submodules k
  have hle1 := finrank_le_of_span_fin8 k (uP1 k) hsp.1
  have hle2 := finrank_le_of_span_fin8 k (pP2 k) hsp.2.1
  have hle3 := finrank_le_of_span_fin8 k (qP3 k) hsp.2.2
  have hsum : Module.finrank k (P1 k) + (Module.finrank k (P2 k) + Module.finrank k (P3 k)) = 24 := by
    let e : A4 k ≃ₗ[k] P1 k × P2 k × P3 k := (equivProd k).restrictScalars k
    rw [← finrank_A4 k, e.finrank_eq, Module.finrank_prod, Module.finrank_prod]
  omega

private noncomputable def uBasis : Module.Basis (Fin 8) k (P1 k) :=
  basisOfTopLeSpanOfCardEqFinrank (uP1 k) (by rw [(upq_span_submodules k).1]) (by rw [(finrank_P123 k).1, Fintype.card_fin])

private lemma uBasis_coe : ⇑(uBasis k) = uP1 k :=
  coe_basisOfTopLeSpanOfCardEqFinrank _ _ _

private noncomputable def pBasis : Module.Basis (Fin 8) k (P2 k) :=
  basisOfTopLeSpanOfCardEqFinrank (pP2 k) (by rw [(upq_span_submodules k).2.1]) (by rw [(finrank_P123 k).2.1, Fintype.card_fin])

private lemma pBasis_coe : ⇑(pBasis k) = pP2 k :=
  coe_basisOfTopLeSpanOfCardEqFinrank _ _ _

private lemma smul_comm_k_A4 {Q : Type*} [AddCommGroup Q] [Module (A4 k) Q] [Module k Q]
    [IsScalarTower k (A4 k) Q] (c : k) (a : A4 k) (q : Q) : a • (c • q) = c • (a • q) := by
  calc a • (c • q) = a • ((algebraMap k (A4 k) c) • q) := by
        rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
    _ = (a * algebraMap k (A4 k) c) • q := by rw [← mul_smul]
    _ = (algebraMap k (A4 k) c * a) • q := by rw [Algebra.commutes]
    _ = c • (a • q) := by
        rw [mul_smul, Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]

-- Helper: upgrade k-linear map to A4 k-linear map via generators tau01 and c4
private lemma linearMap_of_gens {M N : Type*}
    [AddCommGroup M] [Module (A4 k) M] [Module k M] [IsScalarTower k (A4 k) M]
    [AddCommGroup N] [Module (A4 k) N] [Module k N] [IsScalarTower k (A4 k) N]
    (f : M →ₗ[k] N) {ι : Type*} (v : ι → M) (hv : Submodule.span k (Set.range v) = ⊤)
    (h6 : ∀ i, f ((MonoidAlgebra.single (permTable ⟨6, by decide⟩) (1 : k)) • v i) =
        (MonoidAlgebra.single (permTable ⟨6, by decide⟩) (1 : k)) • f (v i))
    (h9 : ∀ i, f ((MonoidAlgebra.single (permTable ⟨9, by decide⟩) (1 : k)) • v i) =
        (MonoidAlgebra.single (permTable ⟨9, by decide⟩) (1 : k)) • f (v i)) :
    ∀ (a : A4 k) (m : M), f (a • m) = a • f m := by
  let S : Subgroup (Equiv.Perm (Fin 4)) := {
    carrier := { g | ∀ m : M, f ((MonoidAlgebra.single g (1 : k)) • m) = (MonoidAlgebra.single g (1 : k)) • f m }
    one_mem' := fun m => by
      change f ((1 : A4 k) • m) = (1 : A4 k) • f m
      simp
    mul_mem' := fun {g h} hg hh m => by
      have hm : MonoidAlgebra.single (g * h) (1 : k) =
          MonoidAlgebra.single g (1 : k) * MonoidAlgebra.single h (1 : k) := by
        rw [MonoidAlgebra.single_mul_single, one_mul]
      rw [hm, mul_smul, mul_smul, hg, hh]
    inv_mem' := fun {g} hg m => by
      have hmul : MonoidAlgebra.single g (1 : k) * MonoidAlgebra.single g⁻¹ (1 : k) = 1 := by
        rw [MonoidAlgebra.single_mul_single, one_mul, mul_inv_cancel]; rfl
      have h1 : (MonoidAlgebra.single g (1 : k)) • ((MonoidAlgebra.single g⁻¹ (1 : k)) • m) = m := by
        rw [← mul_smul, hmul, one_smul]
      have h2 := hg ((MonoidAlgebra.single g⁻¹ (1 : k)) • m)
      rw [h1] at h2
      have hmul2 : MonoidAlgebra.single g⁻¹ (1 : k) * MonoidAlgebra.single g (1 : k) = 1 := by
        rw [MonoidAlgebra.single_mul_single, one_mul, inv_mul_cancel]; rfl
      have h3 := congrArg (fun n : N => (MonoidAlgebra.single g⁻¹ (1 : k)) • n) h2.symm
      rw [← mul_smul, hmul2, one_smul] at h3
      exact h3
  }
  have h_on_span (g : Equiv.Perm (Fin 4))
      (hg : ∀ i, f ((MonoidAlgebra.single g (1 : k)) • v i) = (MonoidAlgebra.single g (1 : k)) • f (v i)) :
      g ∈ S := by
    intro m
    have hm : m ∈ Submodule.span k (Set.range v) := by rw [hv]; trivial
    induction hm using Submodule.span_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact hg i
    | zero => simp
    | add x y _ _ ihx ihy => simp [smul_add, map_add, ihx, ihy]
    | smul c x _ ihx => rw [smul_comm_k_A4 k c (MonoidAlgebra.single g 1) x, map_smul, ihx, ← smul_comm_k_A4 k, map_smul]
  have hS_top : S = ⊤ := by
    rw [eq_top_iff, ← closure_tau01_c4, Subgroup.closure_le]
    intro g hg
    rcases hg with rfl | rfl
    · exact h_on_span _ h6
    · exact h_on_span _ h9
  intro a m
  conv_lhs => rw [alg_eq_sum_toAlg k a, Finset.sum_smul, map_sum]
  conv_rhs => rw [alg_eq_sum_toAlg k a, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_assoc, toAlg_shift, map_smul, smul_assoc]
  have hgi : permTable i ∈ S := by rw [hS_top]; trivial
  rw [hgi]

-- Submodule invariance helper
private lemma submodule_of_gens {P : Type*}
    [AddCommGroup P] [Module (A4 k) P] [Module k P] [IsScalarTower k (A4 k) P]
    (M : Submodule k P)
    (h6 : ∀ x ∈ M, (MonoidAlgebra.single (permTable ⟨6, by decide⟩) (1 : k)) • x ∈ M)
    (h9 : ∀ x ∈ M, (MonoidAlgebra.single (permTable ⟨9, by decide⟩) (1 : k)) • x ∈ M) :
    ∀ (a : A4 k) (x : P), x ∈ M → a • x ∈ M := by
  let S : Subgroup (Equiv.Perm (Fin 4)) := {
    carrier := { g | ∀ x ∈ M, (MonoidAlgebra.single g (1 : k)) • x ∈ M }
    one_mem' := fun x hx => by
      have h1 : (MonoidAlgebra.single (1 : Equiv.Perm (Fin 4)) (1 : k)) = 1 := rfl
      rw [h1, one_smul]; exact hx
    mul_mem' := fun {g h} hg hh x hx => by
      have hm : MonoidAlgebra.single (g * h) (1 : k) =
          MonoidAlgebra.single g (1 : k) * MonoidAlgebra.single h (1 : k) := by
        rw [MonoidAlgebra.single_mul_single, one_mul]
      rw [hm, mul_smul]; exact hg _ (hh x hx)
    inv_mem' := fun {g} hg x hx => by
      have hord : g ^ 24 = 1 := by
        have hp : g ^ (Fintype.card (Equiv.Perm (Fin 4))) = 1 := pow_card_eq_one
        rw [Fintype.card_perm, Fintype.card_fin] at hp
        exact hp
      have hinv : g⁻¹ = g ^ 23 := by
        rw [inv_eq_iff_mul_eq_one, ← pow_succ']
        exact hord
      rw [hinv]
      have hpow (n : ℕ) : ∀ y ∈ M, (MonoidAlgebra.single (g ^ n) (1 : k)) • y ∈ M := by
        intro y hy
        induction n with
        | zero =>
          have h1 : (MonoidAlgebra.single ((1 : Equiv.Perm (Fin 4))) (1 : k)) = 1 := rfl
          rw [pow_zero, h1, one_smul]; exact hy
        | succ n ih =>
          rw [pow_succ']
          have hm : MonoidAlgebra.single (g * g ^ n) (1 : k) =
              MonoidAlgebra.single g (1 : k) * MonoidAlgebra.single (g ^ n) (1 : k) := by
            rw [MonoidAlgebra.single_mul_single, one_mul]
          rw [hm, mul_smul]; exact hg _ ih
      exact hpow 23 x hx
  }
  have hS : S = ⊤ := by
    rw [eq_top_iff, ← closure_tau01_c4, Subgroup.closure_le]
    intro g hg; rcases hg with rfl | rfl <;> assumption
  intro a x hx
  rw [alg_eq_sum_toAlg k a, Finset.sum_smul]
  refine M.sum_mem fun i _ => ?_
  rw [smul_assoc, toAlg_shift]
  refine M.smul_mem _ ?_
  have hgi : permTable i ∈ S := by rw [hS]; trivial
  exact hgi x hx

-- Build M1_r and M2_r submodules!
private def idx1 (r : ℕ) : Set (Fin 8) := match r with | 0 => Set.univ | 1 => {i | 1 ≤ i.val} | 2 => {i | 4 ≤ i.val} | 3 => {i | 7 ≤ i.val} | _ => ∅
private def idx2 (r : ℕ) : Set (Fin 8) := match r with | 0 => Set.univ | 1 => {i | 2 ≤ i.val} | 2 => {i | 5 ≤ i.val} | 3 => {i | 6 ≤ i.val} | _ => ∅

private def dot8Loop : ℕ → BitVec 8 → BitVec 8 → Bool
  | 0, _, _ => false
  | n + 1, a, b => xor (dot8Loop n a b) (a.getLsbD n && b.getLsbD n)

private def dot8 (a b : BitVec 8) : Bool := dot8Loop 8 a b

private def xorTblLoop : ℕ → Vector (BitVec 8) 8 → BitVec 8 → BitVec 8
  | 0, _, _ => 0#8
  | n + 1, tbl, c =>
    let rest := xorTblLoop n tbl c
    if hn : n < 8 then
      if c.getLsbD n then rest ^^^ tbl.get ⟨n, hn⟩ else rest
    else rest

private def xorTbl (tbl : Vector (BitVec 8) 8) (c : BitVec 8) : BitVec 8 :=
  xorTblLoop 8 tbl c

private def xorBoolLoop : ℕ → (ℕ → Bool) → Bool
  | 0, _ => false
  | n + 1, f => xor (xorBoolLoop n f) (f n)

private lemma xorTblLoop_getLsbD (n : ℕ) (hn : n ≤ 8) (tbl : Vector (BitVec 8) 8) (c : BitVec 8) (m : Fin 8) :
    (xorTblLoop n tbl c).getLsbD m.val =
      xorBoolLoop n (fun i => if hi : i < 8 then c.getLsbD i && (tbl.get ⟨i, hi⟩).getLsbD m.val else false) := by
  induction n with
  | zero => simp [xorTblLoop, xorBoolLoop]
  | succ n ih =>
    dsimp only [xorTblLoop, xorBoolLoop]
    rw [dif_pos (by omega), dif_pos (by omega)]
    by_cases hcn : c.getLsbD n
    · simp only [hcn, ite_true, BitVec.getLsbD_xor, Bool.true_and, ih (Nat.le_of_succ_le hn)]
    · simp only [hcn, Bool.false_eq_true, ite_false, Bool.false_and, Bool.xor_false, ih (Nat.le_of_succ_le hn)]

private lemma sum_if_bool_eq_xor {P : Type*} [AddCommGroup P] [Module k P]
    (x : P) (n : ℕ) (hn : n ≤ 8) (f : ℕ → Bool) :
    (∑ i : Fin n, if f i.val then x else 0) = if xorBoolLoop n f then x else 0 := by
  induction n with
  | zero => simp [xorBoolLoop]
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, xorBoolLoop]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih (Nat.le_of_succ_le hn)]
    have hx : x + x = 0 := by
      calc x + x = (1 : k) • x + (1 : k) • x := by simp
        _ = ((1 : k) + 1) • x := by rw [← add_smul]
        _ = 0 := by rw [one_add_one_k, zero_smul]
    by_cases h1 : xorBoolLoop n f <;> by_cases h2 : f n <;> simp [h1, h2, hx]

private lemma sum_if_getLsbD_tbl {P : Type*} [AddCommGroup P] [Module k P]
    (v : Fin 8 → P) (tbl : Vector (BitVec 8) 8) (c : BitVec 8) :
    (∑ i : Fin 8, if c.getLsbD i.val then (∑ m : Fin 8, if (tbl.get i).getLsbD m.val then v m else 0) else 0) =
      ∑ m : Fin 8, if (xorTbl tbl c).getLsbD m.val then v m else 0 := by
  have h1 : (∑ i : Fin 8, if c.getLsbD i.val then (∑ m : Fin 8, if (tbl.get i).getLsbD m.val then v m else 0) else 0) =
      ∑ i : Fin 8, ∑ m : Fin 8, if c.getLsbD i.val && (tbl.get i).getLsbD m.val then v m else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    cases c.getLsbD i.val <;> simp
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  have h2 := sum_if_bool_eq_xor (k := k) (v m) 8 le_rfl
    (fun i => if hi : i < 8 then c.getLsbD i && (tbl.get ⟨i, hi⟩).getLsbD m.val else false)
  have h3 := xorTblLoop_getLsbD 8 le_rfl tbl c m
  dsimp only [Fin.eta] at h2
  rw [← h3] at h2
  exact h2

private lemma sum_if_getLsbD_add {P : Type*} [AddCommGroup P] [Module k P]
    (v : Fin 8 → P) (a b : BitVec 8) :
    (∑ m : Fin 8, if a.getLsbD m.val then v m else 0) +
      (∑ m : Fin 8, if b.getLsbD m.val then v m else 0) =
      ∑ m : Fin 8, if (a ^^^ b).getLsbD m.val then v m else 0 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hx : v m + v m = 0 := by
    calc v m + v m = (1 : k) • v m + (1 : k) • v m := by simp
      _ = ((1 : k) + 1) • v m := by rw [← add_smul]
      _ = 0 := by rw [one_add_one_k, zero_smul]
  rw [BitVec.getLsbD_xor]
  cases a.getLsbD m.val <;> cases b.getLsbD m.val <;> simp [hx]

private lemma sum_if_getLsbD_single {P : Type*} [AddCommGroup P]
    (v : Fin 8 → P) (m : Fin 8) :
    (∑ j : Fin 8, if (1#8 <<< m.val).getLsbD j.val then v j else 0) = v m := by
  have hbit : ∀ j : Fin 8, (1#8 <<< m.val).getLsbD j.val = decide (j = m) := by
    intro j
    revert m j; decide
  simp_rw [hbit]
  rw [Finset.sum_eq_single m]
  · simp
  · intro j _ hj; simp [hj]
  · intro hm; exact absurd (Finset.mem_univ m) hm

-- Uniform basis action helper for P1 (uVec, uP1) and P2 (pVec, pP2)
private lemma mul_expand8_sub {eMask : BitVec 24} {vec : Vector (BitVec 24) 8}
    (v : Fin 8 → ↥(pSub k (toAlg k eMask))) (hv : ∀ i, (v i).1 = toAlg k (vec.get i))
    {a : BitVec 24} {c : BitVec 8} {i : Fin 8}
    (h : mul24 a (vec.get i) = expand8 vec c) :
    (toAlg k a) • v i = ∑ m : Fin 8, if c.getLsbD m.val then v m else 0 := by
  apply Subtype.ext
  change toAlg k a * (v i).1 = (∑ m : Fin 8, if c.getLsbD m.val then v m else 0).1
  rw [hv i, ← toAlg_mul, h, toAlg_expand8]
  simp only [Submodule.coe_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with hm
  · exact (hv m).symm
  · rfl

private lemma u_mul_basis_tbl :
    (∀ i : Fin 8, (MonoidAlgebra.single (permTable ⟨6, by decide⟩) (1 : k)) • uP1 k i =
      ∑ m : Fin 8, if (uTauTbl.get i).getLsbD m.val then uP1 k m else 0) ∧
    (∀ i : Fin 8, (MonoidAlgebra.single (permTable ⟨9, by decide⟩) (1 : k)) • uP1 k i =
      ∑ m : Fin 8, if (uC4Tbl.get i).getLsbD m.val then uP1 k m else 0) ∧
    (∀ i : Fin 8, (toAlg k v1Mask) • uP1 k i =
      ∑ m : Fin 8, if (uV1Tbl.get i).getLsbD m.val then uP1 k m else 0) ∧
    (∀ i : Fin 8, (toAlg k v2Mask) • uP1 k i =
      ∑ m : Fin 8, if (uV2Tbl.get i).getLsbD m.val then uP1 k m else 0) ∧
    (∀ i : Fin 8, (toAlg k zMask) • uP1 k i =
      ∑ m : Fin 8, if (uZTbl.get i).getLsbD m.val then uP1 k m else 0) := by
  have hf := u_action_facts
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [← toAlg_shift k ⟨6, by decide⟩]; exact mul_expand8_sub k (uP1 k) (fun _ => rfl) (hf.1 i)
  · rw [← toAlg_shift k ⟨9, by decide⟩]; exact mul_expand8_sub k (uP1 k) (fun _ => rfl) (hf.2.1 i)
  · exact mul_expand8_sub k (uP1 k) (fun _ => rfl) (hf.2.2.1 i)
  · exact mul_expand8_sub k (uP1 k) (fun _ => rfl) (hf.2.2.2.1 i)
  · exact mul_expand8_sub k (uP1 k) (fun _ => rfl) (hf.2.2.2.2 i)

private lemma p_mul_basis_tbl :
    (∀ i : Fin 8, (MonoidAlgebra.single (permTable ⟨6, by decide⟩) (1 : k)) • pP2 k i =
      ∑ m : Fin 8, if (pTauTbl.get i).getLsbD m.val then pP2 k m else 0) ∧
    (∀ i : Fin 8, (MonoidAlgebra.single (permTable ⟨9, by decide⟩) (1 : k)) • pP2 k i =
      ∑ m : Fin 8, if (pC4Tbl.get i).getLsbD m.val then pP2 k m else 0) ∧
    (∀ i : Fin 8, (toAlg k v1Mask) • pP2 k i =
      ∑ m : Fin 8, if (pV1Tbl.get i).getLsbD m.val then pP2 k m else 0) ∧
    (∀ i : Fin 8, (toAlg k v2Mask) • pP2 k i =
      ∑ m : Fin 8, if (pV2Tbl.get i).getLsbD m.val then pP2 k m else 0) ∧
    (∀ i : Fin 8, (toAlg k zMask) • pP2 k i =
      ∑ m : Fin 8, if (pZTbl.get i).getLsbD m.val then pP2 k m else 0) := by
  have hf := p_action_facts
  refine ⟨fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
  · rw [← toAlg_shift k ⟨6, by decide⟩]; exact mul_expand8_sub k (pP2 k) (fun _ => rfl) (hf.1 i)
  · rw [← toAlg_shift k ⟨9, by decide⟩]; exact mul_expand8_sub k (pP2 k) (fun _ => rfl) (hf.2.1 i)
  · exact mul_expand8_sub k (pP2 k) (fun _ => rfl) (hf.2.2.1 i)
  · exact mul_expand8_sub k (pP2 k) (fun _ => rfl) (hf.2.2.2.1 i)
  · exact mul_expand8_sub k (pP2 k) (fun _ => rfl) (hf.2.2.2.2 i)

-- Filtration submodules
private noncomputable def makeKSub {P : Type*} [AddCommGroup P] [Module k P]
    (v : Fin 8 → P) (cut : ℕ) : Submodule k P :=
  Submodule.span k (Set.range (fun i : { i : Fin 8 // cut ≤ i.val } => v i.1))

private lemma mem_makeKSub_of_mask {P : Type*} [AddCommGroup P] [Module k P]
    (v : Fin 8 → P) (cut : ℕ) (mask : BitVec 8)
    (hmask : ∀ m : Fin 8, m.val < cut → mask.getLsbD m.val = false) :
    (∑ m : Fin 8, if mask.getLsbD m.val then v m else 0) ∈ makeKSub k v cut := by
  refine Submodule.sum_mem _ fun m _ => ?_
  by_cases hm : m.val < cut
  · rw [hmask m hm]; simp
  · split_ifs
    · exact Submodule.subset_span ⟨⟨m, by omega⟩, rfl⟩
    · exact zero_mem _

private noncomputable def makeA4Sub {P : Type*}
    [AddCommGroup P] [Module (A4 k) P] [Module k P] [IsScalarTower k (A4 k) P]
    (v : Fin 8 → P) (cut : ℕ)
    (htau : ∀ i : Fin 8, cut ≤ i.val →
      (MonoidAlgebra.single (permTable ⟨6, by decide⟩) (1 : k)) • v i ∈ makeKSub k v cut)
    (hc4 : ∀ i : Fin 8, cut ≤ i.val →
      (MonoidAlgebra.single (permTable ⟨9, by decide⟩) (1 : k)) • v i ∈ makeKSub k v cut) :
    Submodule (A4 k) P := {
  toAddSubmonoid := (makeKSub k v cut).toAddSubmonoid
  smul_mem' := fun a x hx => by
    have hsc : ∀ (c : k) (g : A4 k) (q : P), g • (c • q) = c • (g • q) := by
      intro c g q
      calc g • (c • q) = g • ((algebraMap k (A4 k) c) • q) := by
            rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
        _ = (g * algebraMap k (A4 k) c) • q := by rw [← mul_smul]
        _ = (algebraMap k (A4 k) c * g) • q := by rw [Algebra.commutes]
        _ = c • (g • q) := by
            rw [mul_smul, Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
    refine submodule_of_gens k (makeKSub k v cut) ?_ ?_ a x hx
    · intro y hy
      induction hy using Submodule.span_induction with
      | mem z hz => obtain ⟨⟨i, hi⟩, rfl⟩ := hz; exact htau i hi
      | zero => simp
      | add x y _ _ ihx ihy => rw [smul_add]; exact (makeKSub k v cut).add_mem ihx ihy
      | smul c x _ ihx =>
        rw [hsc]
        exact (makeKSub k v cut).smul_mem c ihx
    · intro y hy
      induction hy using Submodule.span_induction with
      | mem z hz => obtain ⟨⟨i, hi⟩, rfl⟩ := hz; exact hc4 i hi
      | zero => simp
      | add x y _ _ ihx ihy => rw [smul_add]; exact (makeKSub k v cut).add_mem ihx ihy
      | smul c x _ ihx =>
        rw [hsc]
        exact (makeKSub k v cut).smul_mem c ihx
}

private lemma makeA4Sub_mono {P : Type*}
    [AddCommGroup P] [Module (A4 k) P] [Module k P] [IsScalarTower k (A4 k) P]
    (v : Fin 8 → P) {c0 c1 : ℕ} (hc : c0 ≤ c1)
    {htau0 hc40 htau1 hc41} :
    makeA4Sub k v c1 htau1 hc41 ≤ makeA4Sub k v c0 htau0 hc40 := by
  change (makeKSub k v c1 : Set P) ⊆ makeKSub k v c0
  change makeKSub k v c1 ≤ makeKSub k v c0
  rw [makeKSub, makeKSub, Submodule.span_le]
  rintro _ ⟨⟨i, hi⟩, rfl⟩
  exact Submodule.subset_span ⟨⟨i, le_trans hc hi⟩, rfl⟩

private lemma makeA4Sub_zero_eq_top_of_span {P : Type*}
    [AddCommGroup P] [Module (A4 k) P] [Module k P] [IsScalarTower k (A4 k) P]
    (v : Fin 8 → P) (hsp_eq : Submodule.span k (Set.range v) = ⊤) {htau hc4} :
    makeA4Sub k v 0 htau hc4 = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have hx : x ∈ makeKSub k v 0 := by
    rw [makeKSub]
    have hsp : Set.range (fun i : { i : Fin 8 // 0 ≤ i.val } => v i.1) = Set.range v := by
      ext y; simp
    rw [hsp, hsp_eq]
    trivial
  exact hx

private lemma makeA4Sub_zero_eq_top {P : Type*}
    [AddCommGroup P] [Module (A4 k) P] [Module k P] [IsScalarTower k (A4 k) P]
    (b : Module.Basis (Fin 8) k P) {htau hc4} :
    makeA4Sub k b 0 htau hc4 = ⊤ :=
  makeA4Sub_zero_eq_top_of_span k b b.span_eq

private lemma makeA4Sub_eight_eq_bot {P : Type*}
    [AddCommGroup P] [Module (A4 k) P] [Module k P] [IsScalarTower k (A4 k) P]
    (v : Fin 8 → P) {htau hc4} :
    makeA4Sub k v 8 htau hc4 = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hx' : x ∈ makeKSub k v 8 := hx
  rw [makeKSub] at hx'
  have hemp : Set.range (fun i : { i : Fin 8 // 8 ≤ i.val } => v i.1) = ∅ := by
    ext y; simp only [Set.mem_range, Set.mem_empty_iff_false, iff_false, not_exists]
    rintro ⟨i, hi⟩; omega
  rw [hemp, Submodule.span_empty] at hx'
  exact hx'

private lemma filtration_invar_bool :
    (∀ i : Fin 8, 1 ≤ i.val → ∀ m : Fin 8, m.val < 1 → (uTauTbl.get i).getLsbD m.val = false ∧ (uC4Tbl.get i).getLsbD m.val = false) ∧
    (∀ i : Fin 8, 4 ≤ i.val → ∀ m : Fin 8, m.val < 4 → (uTauTbl.get i).getLsbD m.val = false ∧ (uC4Tbl.get i).getLsbD m.val = false) ∧
    (∀ i : Fin 8, 7 ≤ i.val → ∀ m : Fin 8, m.val < 7 → (uTauTbl.get i).getLsbD m.val = false ∧ (uC4Tbl.get i).getLsbD m.val = false) ∧
    (∀ i : Fin 8, 2 ≤ i.val → ∀ m : Fin 8, m.val < 2 → (pTauTbl.get i).getLsbD m.val = false ∧ (pC4Tbl.get i).getLsbD m.val = false) ∧
    (∀ i : Fin 8, 5 ≤ i.val → ∀ m : Fin 8, m.val < 5 → (pTauTbl.get i).getLsbD m.val = false ∧ (pC4Tbl.get i).getLsbD m.val = false) ∧
    (∀ i : Fin 8, 6 ≤ i.val → ∀ m : Fin 8, m.val < 6 → (pTauTbl.get i).getLsbD m.val = false ∧ (pC4Tbl.get i).getLsbD m.val = false) := by
  decide

private lemma filtration_drop_u_bool :
    (∀ i : Fin 8, ∀ m : Fin 8, m.val < 1 → (uV1Tbl.get i).getLsbD m.val = false ∧ (uV2Tbl.get i).getLsbD m.val = false ∧ (uZTbl.get i).getLsbD m.val = false) ∧
    (∀ i : Fin 8, 1 ≤ i.val → ∀ m : Fin 8, m.val < 4 → (uV1Tbl.get i).getLsbD m.val = false ∧ (uV2Tbl.get i).getLsbD m.val = false ∧ (uZTbl.get i).getLsbD m.val = false) ∧
    (∀ i : Fin 8, 4 ≤ i.val → ∀ m : Fin 8, m.val < 7 → (uV1Tbl.get i).getLsbD m.val = false ∧ (uV2Tbl.get i).getLsbD m.val = false ∧ (uZTbl.get i).getLsbD m.val = false) ∧
    (∀ i : Fin 8, 7 ≤ i.val → ∀ m : Fin 8, m.val < 8 → (uV1Tbl.get i).getLsbD m.val = false ∧ (uV2Tbl.get i).getLsbD m.val = false ∧ (uZTbl.get i).getLsbD m.val = false) := by
  decide

private lemma filtration_drop_p_bool :
    (∀ i : Fin 8, ∀ m : Fin 8, m.val < 2 → (pV1Tbl.get i).getLsbD m.val = false ∧ (pV2Tbl.get i).getLsbD m.val = false ∧ (pZTbl.get i).getLsbD m.val = false) ∧
    (∀ i : Fin 8, 2 ≤ i.val → ∀ m : Fin 8, m.val < 5 → (pV1Tbl.get i).getLsbD m.val = false ∧ (pV2Tbl.get i).getLsbD m.val = false ∧ (pZTbl.get i).getLsbD m.val = false) ∧
    (∀ i : Fin 8, 5 ≤ i.val → ∀ m : Fin 8, m.val < 6 → (pV1Tbl.get i).getLsbD m.val = false ∧ (pV2Tbl.get i).getLsbD m.val = false ∧ (pZTbl.get i).getLsbD m.val = false) ∧
    (∀ i : Fin 8, 6 ≤ i.val → ∀ m : Fin 8, m.val < 8 → (pV1Tbl.get i).getLsbD m.val = false ∧ (pV2Tbl.get i).getLsbD m.val = false ∧ (pZTbl.get i).getLsbD m.val = false) := by
  decide

private noncomputable def M1 (r : ℕ) : Submodule (A4 k) (P1 k) :=
  match r with
  | 0 => makeA4Sub k (uP1 k) 0
      (fun i _ => by rw [(u_mul_basis_tbl k).1 i]; exact mem_makeKSub_of_mask k _ 0 _ (fun _ hm => by omega))
      (fun i _ => by rw [(u_mul_basis_tbl k).2.1 i]; exact mem_makeKSub_of_mask k _ 0 _ (fun _ hm => by omega))
  | 1 => makeA4Sub k (uP1 k) 1
      (fun i hi => by rw [(u_mul_basis_tbl k).1 i]; exact mem_makeKSub_of_mask k _ 1 _ fun m hm => (filtration_invar_bool.1 i hi m hm).1)
      (fun i hi => by rw [(u_mul_basis_tbl k).2.1 i]; exact mem_makeKSub_of_mask k _ 1 _ fun m hm => (filtration_invar_bool.1 i hi m hm).2)
  | 2 => makeA4Sub k (uP1 k) 4
      (fun i hi => by rw [(u_mul_basis_tbl k).1 i]; exact mem_makeKSub_of_mask k _ 4 _ fun m hm => (filtration_invar_bool.2.1 i hi m hm).1)
      (fun i hi => by rw [(u_mul_basis_tbl k).2.1 i]; exact mem_makeKSub_of_mask k _ 4 _ fun m hm => (filtration_invar_bool.2.1 i hi m hm).2)
  | 3 => makeA4Sub k (uP1 k) 7
      (fun i hi => by rw [(u_mul_basis_tbl k).1 i]; exact mem_makeKSub_of_mask k _ 7 _ fun m hm => (filtration_invar_bool.2.2.1 i hi m hm).1)
      (fun i hi => by rw [(u_mul_basis_tbl k).2.1 i]; exact mem_makeKSub_of_mask k _ 7 _ fun m hm => (filtration_invar_bool.2.2.1 i hi m hm).2)
  | _ => makeA4Sub k (uP1 k) 8
      (fun i hi => by omega)
      (fun i hi => by omega)

private noncomputable def M2 (r : ℕ) : Submodule (A4 k) (P2 k) :=
  match r with
  | 0 => makeA4Sub k (pP2 k) 0
      (fun i _ => by rw [(p_mul_basis_tbl k).1 i]; exact mem_makeKSub_of_mask k _ 0 _ (fun _ hm => by omega))
      (fun i _ => by rw [(p_mul_basis_tbl k).2.1 i]; exact mem_makeKSub_of_mask k _ 0 _ (fun _ hm => by omega))
  | 1 => makeA4Sub k (pP2 k) 2
      (fun i hi => by rw [(p_mul_basis_tbl k).1 i]; exact mem_makeKSub_of_mask k _ 2 _ fun m hm => (filtration_invar_bool.2.2.2.1 i hi m hm).1)
      (fun i hi => by rw [(p_mul_basis_tbl k).2.1 i]; exact mem_makeKSub_of_mask k _ 2 _ fun m hm => (filtration_invar_bool.2.2.2.1 i hi m hm).2)
  | 2 => makeA4Sub k (pP2 k) 5
      (fun i hi => by rw [(p_mul_basis_tbl k).1 i]; exact mem_makeKSub_of_mask k _ 5 _ fun m hm => (filtration_invar_bool.2.2.2.2.1 i hi m hm).1)
      (fun i hi => by rw [(p_mul_basis_tbl k).2.1 i]; exact mem_makeKSub_of_mask k _ 5 _ fun m hm => (filtration_invar_bool.2.2.2.2.1 i hi m hm).2)
  | 3 => makeA4Sub k (pP2 k) 6
      (fun i hi => by rw [(p_mul_basis_tbl k).1 i]; exact mem_makeKSub_of_mask k _ 6 _ fun m hm => (filtration_invar_bool.2.2.2.2.2 i hi m hm).1)
      (fun i hi => by rw [(p_mul_basis_tbl k).2.1 i]; exact mem_makeKSub_of_mask k _ 6 _ fun m hm => (filtration_invar_bool.2.2.2.2.2 i hi m hm).2)
  | _ => makeA4Sub k (pP2 k) 8
      (fun i hi => by omega)
      (fun i hi => by omega)

private lemma M1_ge4 (r : ℕ) (hr : 4 ≤ r) : M1 k r = ⊥ := by
  have h : M1 k r = makeA4Sub k (uP1 k) 8 (fun i hi => by omega) (fun i hi => by omega) := by
    rcases r with _ | _ | _ | _ | r <;> [omega; omega; omega; omega; rfl]
  rw [h]; exact makeA4Sub_eight_eq_bot k (uP1 k)

private lemma M2_ge4 (r : ℕ) (hr : 4 ≤ r) : M2 k r = ⊥ := by
  have h : M2 k r = makeA4Sub k (pP2 k) 8 (fun i hi => by omega) (fun i hi => by omega) := by
    rcases r with _ | _ | _ | _ | r <;> [omega; omega; omega; omega; rfl]
  rw [h]; exact makeA4Sub_eight_eq_bot k (pP2 k)

private lemma M1_4 : M1 k 4 = makeA4Sub k (uP1 k) 8 (fun _ hi => by omega) (fun _ hi => by omega) := rfl

private lemma M2_4 : M2 k 4 = makeA4Sub k (pP2 k) 8 (fun _ hi => by omega) (fun _ hi => by omega) := rfl

private def witnessTripleP1 (r : ℕ) (m : Fin 8) : BitVec 8 × BitVec 8 × BitVec 8 :=
  match r, m.val with
  | 0, 1 => (0x0#8, 0x0#8, 0x1#8)
  | 0, 2 => (0x1#8, 0x0#8, 0x0#8)
  | 0, 3 => (0x0#8, 0x1#8, 0x0#8)
  | 0, 4 => (0x8#8, 0x0#8, 0x0#8)
  | 0, 5 => (0x2#8, 0x0#8, 0x0#8)
  | 0, 6 => (0x0#8, 0x2#8, 0x0#8)
  | 0, 7 => (0x40#8, 0x0#8, 0x0#8)
  | 1, 4 => (0x8#8, 0x0#8, 0x0#8)
  | 1, 5 => (0x2#8, 0x0#8, 0x0#8)
  | 1, 6 => (0x0#8, 0x2#8, 0x0#8)
  | 1, 7 => (0x40#8, 0x0#8, 0x0#8)
  | 2, 7 => (0x40#8, 0x0#8, 0x0#8)
  | _, _ => (0x0#8, 0x0#8, 0x0#8)

private def witnessTripleP2 (r : ℕ) (m : Fin 8) : BitVec 8 × BitVec 8 × BitVec 8 :=
  match r, m.val with
  | 0, 2 => (0x1#8, 0x0#8, 0x0#8)
  | 0, 3 => (0x0#8, 0x1#8, 0x0#8)
  | 0, 4 => (0x0#8, 0x2#8, 0x0#8)
  | 0, 5 => (0x0#8, 0x0#8, 0x8#8)
  | 0, 6 => (0x8#8, 0x0#8, 0x0#8)
  | 0, 7 => (0x10#8, 0x0#8, 0x0#8)
  | 1, 5 => (0x0#8, 0x0#8, 0x8#8)
  | 1, 6 => (0x8#8, 0x0#8, 0x0#8)
  | 1, 7 => (0x10#8, 0x0#8, 0x0#8)
  | 2, 6 => (0x20#8, 0x0#8, 0x0#8)
  | 2, 7 => (0x20#8, 0x20#8, 0x0#8)
  | _, _ => (0x0#8, 0x0#8, 0x0#8)

private lemma witness_u_bool :
    (∀ m : Fin 8, 1 ≤ m.val →
      let w := witnessTripleP1 0 m
      (xorTbl uV1Tbl w.1 ^^^ xorTbl uV2Tbl w.2.1 ^^^ xorTbl uZTbl w.2.2) = 1#8 <<< m.val) ∧
    (∀ m : Fin 8, 4 ≤ m.val →
      let w := witnessTripleP1 1 m
      (∀ i : Fin 8, i.val < 1 → w.1.getLsbD i.val = false ∧ w.2.1.getLsbD i.val = false ∧ w.2.2.getLsbD i.val = false) ∧
      (xorTbl uV1Tbl w.1 ^^^ xorTbl uV2Tbl w.2.1 ^^^ xorTbl uZTbl w.2.2) = 1#8 <<< m.val) ∧
    (∀ m : Fin 8, 7 ≤ m.val →
      let w := witnessTripleP1 2 m
      (∀ i : Fin 8, i.val < 4 → w.1.getLsbD i.val = false ∧ w.2.1.getLsbD i.val = false ∧ w.2.2.getLsbD i.val = false) ∧
      (xorTbl uV1Tbl w.1 ^^^ xorTbl uV2Tbl w.2.1 ^^^ xorTbl uZTbl w.2.2) = 1#8 <<< m.val) := by
  decide

private lemma witness_p_bool :
    (∀ m : Fin 8, 2 ≤ m.val →
      let w := witnessTripleP2 0 m
      (xorTbl pV1Tbl w.1 ^^^ xorTbl pV2Tbl w.2.1 ^^^ xorTbl pZTbl w.2.2) = 1#8 <<< m.val) ∧
    (∀ m : Fin 8, 5 ≤ m.val →
      let w := witnessTripleP2 1 m
      (∀ i : Fin 8, i.val < 2 → w.1.getLsbD i.val = false ∧ w.2.1.getLsbD i.val = false ∧ w.2.2.getLsbD i.val = false) ∧
      (xorTbl pV1Tbl w.1 ^^^ xorTbl pV2Tbl w.2.1 ^^^ xorTbl pZTbl w.2.2) = 1#8 <<< m.val) ∧
    (∀ m : Fin 8, 6 ≤ m.val →
      let w := witnessTripleP2 2 m
      (∀ i : Fin 8, i.val < 5 → w.1.getLsbD i.val = false ∧ w.2.1.getLsbD i.val = false ∧ w.2.2.getLsbD i.val = false) ∧
      (xorTbl pV1Tbl w.1 ^^^ xorTbl pV2Tbl w.2.1 ^^^ xorTbl pZTbl w.2.2) = 1#8 <<< m.val) := by
  decide

private lemma ker_Phi_smul_le_helper {P : Type*}
    [AddCommGroup P] [Module (A4 k) P] [Module k P] [IsScalarTower k (A4 k) P]
    (v : Fin 8 → P) {c0 c1 : ℕ}
    {htau0 hc40 htau1 hc41}
    (hv1 : ∀ i : Fin 8, c0 ≤ i.val → (toAlg k v1Mask) • v i ∈ makeKSub k v c1)
    (hv2 : ∀ i : Fin 8, c0 ≤ i.val → (toAlg k v2Mask) • v i ∈ makeKSub k v c1)
    (hz  : ∀ i : Fin 8, c0 ≤ i.val → (toAlg k zMask) • v i ∈ makeKSub k v c1) :
    RingHom.ker (Phi k).toRingHom • makeA4Sub k v c0 htau0 hc40 ≤ makeA4Sub k v c1 htau1 hc41 := by
  let M0 := makeA4Sub k v c0 htau0 hc40
  let M1 := makeA4Sub k v c1 htau1 hc41
  rw [Submodule.smul_le]
  intro a ha x hx
  rw [ker_Phi_eq_span k] at ha
  have smul_set_in (mask : BitVec 24) (hgen : ∀ i : Fin 8, c0 ≤ i.val → (toAlg k mask) • v i ∈ makeKSub k v c1) :
      ∀ y ∈ M0, (toAlg k mask) • y ∈ M1 := by
    intro y (hy : y ∈ makeKSub k v c0)
    induction hy using Submodule.span_induction with
    | mem z hz' => obtain ⟨⟨i, hi⟩, rfl⟩ := hz'; exact hgen i hi
    | zero => simp
    | add y1 y2 _ _ ih1 ih2 => rw [smul_add]; exact M1.add_mem ih1 ih2
    | smul c y1 _ ih1 =>
      rw [smul_comm_k_A4 k c (toAlg k mask) y1]
      exact (M1.restrictScalars k).smul_mem c ih1
  change a ∈ (Submodule.span (A4 k) {toAlg k v1Mask, toAlg k v2Mask, toAlg k zMask} : Submodule (A4 k) (A4 k)) at ha
  induction ha using Submodule.span_induction with
  | mem g hg =>
    rcases hg with h | h | h
    · rw [h]; exact smul_set_in v1Mask hv1 x hx
    · rw [h]; exact smul_set_in v2Mask hv2 x hx
    · rw [h]; exact smul_set_in zMask hz x hx
  | zero => simp
  | add a1 a2 _ _ ih1 ih2 => rw [add_smul]; exact M1.add_mem ih1 ih2
  | smul r a1 _ ih1 => rw [smul_eq_mul, mul_smul]; exact M1.smul_mem r ih1

private lemma sub_le_ker_Phi_smul_helper {P : Type*}
    [AddCommGroup P] [Module (A4 k) P] [Module k P] [IsScalarTower k (A4 k) P]
    (v : Fin 8 → P) {c0 c1 : ℕ}
    {htau0 hc40 htau1 hc41}
    {v1Tbl v2Tbl zTbl : Vector (BitVec 8) 8}
    (hv1 : ∀ i : Fin 8, (toAlg k v1Mask) • v i = ∑ m : Fin 8, if (v1Tbl.get i).getLsbD m.val then v m else 0)
    (hv2 : ∀ i : Fin 8, (toAlg k v2Mask) • v i = ∑ m : Fin 8, if (v2Tbl.get i).getLsbD m.val then v m else 0)
    (hz  : ∀ i : Fin 8, (toAlg k zMask) • v i = ∑ m : Fin 8, if (zTbl.get i).getLsbD m.val then v m else 0)
    (w : Fin 8 → BitVec 8 × BitVec 8 × BitVec 8)
    (hw : ∀ m : Fin 8, c1 ≤ m.val →
      (∀ i : Fin 8, i.val < c0 → (w m).1.getLsbD i.val = false ∧ (w m).2.1.getLsbD i.val = false ∧ (w m).2.2.getLsbD i.val = false) ∧
      (xorTbl v1Tbl (w m).1 ^^^ xorTbl v2Tbl (w m).2.1 ^^^ xorTbl zTbl (w m).2.2) = 1#8 <<< m.val) :
    makeA4Sub k v c1 htau1 hc41 ≤ RingHom.ker (Phi k).toRingHom • makeA4Sub k v c0 htau0 hc40 := by
  let J0 := RingHom.ker (Phi k).toRingHom
  let M0 := makeA4Sub k v c0 htau0 hc40
  let M1 := makeA4Sub k v c1 htau1 hc41
  have hker_vz : toAlg k v1Mask ∈ J0 ∧ toAlg k v2Mask ∈ J0 ∧ toAlg k zMask ∈ J0 := by
    have hsp : ∀ x ∈ ({toAlg k v1Mask, toAlg k v2Mask, toAlg k zMask} : Set (A4 k)), x ∈ J0 := by
      intro x hx
      dsimp only [J0]; rw [ker_Phi_eq_span k]
      exact Ideal.subset_span hx
    exact ⟨hsp _ (by simp), hsp _ (by simp), hsp _ (by simp)⟩
  have hsub_k : (makeKSub k v c1 : Submodule k P) ≤ (J0 • M0).restrictScalars k := by
    rw [makeKSub, Submodule.span_le]
    rintro _ ⟨⟨m, hm⟩, rfl⟩
    obtain ⟨hwlo, hwxor⟩ := hw m hm
    have hmem_sum : ∀ (alg : A4 k) (halg : alg ∈ J0) (c : BitVec 8)
        (hc_lo : ∀ i : Fin 8, i.val < c0 → c.getLsbD i.val = false)
        (tbl : Vector (BitVec 8) 8)
        (htbl : ∀ i : Fin 8, alg • v i = ∑ j : Fin 8, if (tbl.get i).getLsbD j.val then v j else 0),
        (∑ j : Fin 8, if (xorTbl tbl c).getLsbD j.val then v j else 0) ∈ J0 • M0 := by
      intro alg halg c hc_lo tbl htbl
      rw [← sum_if_getLsbD_tbl k v tbl c]
      refine (J0 • M0).sum_mem fun i _ => ?_
      by_cases hi : i.val < c0
      · rw [hc_lo i hi]; simp
      · split_ifs
        · rw [← htbl i]
          have hvi : v i ∈ M0 := Submodule.subset_span ⟨⟨i, by omega⟩, rfl⟩
          exact Submodule.smul_mem_smul halg hvi
        · exact zero_mem _
    have hs1 := hmem_sum (toAlg k v1Mask) hker_vz.1 (w m).1 (fun i hi => (hwlo i hi).1) v1Tbl hv1
    have hs2 := hmem_sum (toAlg k v2Mask) hker_vz.2.1 (w m).2.1 (fun i hi => (hwlo i hi).2.1) v2Tbl hv2
    have hs3 := hmem_sum (toAlg k zMask) hker_vz.2.2 (w m).2.2 (fun i hi => (hwlo i hi).2.2) zTbl hz
    have hcomb := (J0 • M0).add_mem ((J0 • M0).add_mem hs1 hs2) hs3
    rw [sum_if_getLsbD_add k, sum_if_getLsbD_add k, hwxor, sum_if_getLsbD_single] at hcomb
    exact hcomb
  intro x hx
  exact hsub_k hx

private lemma ker_Phi_smul_M1 (r : ℕ) :
    RingHom.ker (Phi k).toRingHom • M1 k r = M1 k (r + 1) := by
  have hd := filtration_drop_u_bool
  have hw := witness_u_bool
  have hu := u_mul_basis_tbl k
  rcases r with _ | _ | _ | _ | r
  · dsimp only [M1]
    apply le_antisymm
    · exact ker_Phi_smul_le_helper k (uP1 k)
        (fun i _ => by rw [hu.2.2.1 i]; exact mem_makeKSub_of_mask k _ 1 _ fun m hm => (hd.1 i m hm).1)
        (fun i _ => by rw [hu.2.2.2.1 i]; exact mem_makeKSub_of_mask k _ 1 _ fun m hm => (hd.1 i m hm).2.1)
        (fun i _ => by rw [hu.2.2.2.2 i]; exact mem_makeKSub_of_mask k _ 1 _ fun m hm => (hd.1 i m hm).2.2)
    · exact sub_le_ker_Phi_smul_helper k (uP1 k) hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2
        (witnessTripleP1 0) (fun m hm => ⟨fun _ hi => by omega, hw.1 m hm⟩)
  · dsimp only [M1]
    apply le_antisymm
    · exact ker_Phi_smul_le_helper k (uP1 k)
        (fun i hi => by rw [hu.2.2.1 i]; exact mem_makeKSub_of_mask k _ 4 _ fun m hm => (hd.2.1 i hi m hm).1)
        (fun i hi => by rw [hu.2.2.2.1 i]; exact mem_makeKSub_of_mask k _ 4 _ fun m hm => (hd.2.1 i hi m hm).2.1)
        (fun i hi => by rw [hu.2.2.2.2 i]; exact mem_makeKSub_of_mask k _ 4 _ fun m hm => (hd.2.1 i hi m hm).2.2)
    · exact sub_le_ker_Phi_smul_helper k (uP1 k) hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2
        (witnessTripleP1 1) hw.2.1
  · dsimp only [M1]
    apply le_antisymm
    · exact ker_Phi_smul_le_helper k (uP1 k)
        (fun i hi => by rw [hu.2.2.1 i]; exact mem_makeKSub_of_mask k _ 7 _ fun m hm => (hd.2.2.1 i hi m hm).1)
        (fun i hi => by rw [hu.2.2.2.1 i]; exact mem_makeKSub_of_mask k _ 7 _ fun m hm => (hd.2.2.1 i hi m hm).2.1)
        (fun i hi => by rw [hu.2.2.2.2 i]; exact mem_makeKSub_of_mask k _ 7 _ fun m hm => (hd.2.2.1 i hi m hm).2.2)
    · exact sub_le_ker_Phi_smul_helper k (uP1 k) hu.2.2.1 hu.2.2.2.1 hu.2.2.2.2
        (witnessTripleP1 2) hw.2.2
  · rw [show M1 k (0 + 1 + 1 + 1) = M1 k 3 from rfl, show M1 k (0 + 1 + 1 + 1 + 1) = M1 k 4 from rfl, M1_4]
    dsimp only [M1]
    apply le_antisymm
    · exact ker_Phi_smul_le_helper k (uP1 k)
        (fun i hi => by rw [hu.2.2.1 i]; exact mem_makeKSub_of_mask k _ 8 _ fun m hm => (hd.2.2.2 i hi m hm).1)
        (fun i hi => by rw [hu.2.2.2.1 i]; exact mem_makeKSub_of_mask k _ 8 _ fun m hm => (hd.2.2.2 i hi m hm).2.1)
        (fun i hi => by rw [hu.2.2.2.2 i]; exact mem_makeKSub_of_mask k _ 8 _ fun m hm => (hd.2.2.2 i hi m hm).2.2)
    · rw [makeA4Sub_eight_eq_bot]; exact bot_le
  · rw [M1_ge4 k (r + 4) (by omega), M1_ge4 k (r + 5) (by omega), Submodule.smul_bot]

private lemma ker_Phi_smul_M2 (r : ℕ) :
    RingHom.ker (Phi k).toRingHom • M2 k r = M2 k (r + 1) := by
  have hd := filtration_drop_p_bool
  have hw := witness_p_bool
  have hp := p_mul_basis_tbl k
  rcases r with _ | _ | _ | _ | r
  · dsimp only [M2]
    apply le_antisymm
    · exact ker_Phi_smul_le_helper k (pP2 k)
        (fun i _ => by rw [hp.2.2.1 i]; exact mem_makeKSub_of_mask k _ 2 _ fun m hm => (hd.1 i m hm).1)
        (fun i _ => by rw [hp.2.2.2.1 i]; exact mem_makeKSub_of_mask k _ 2 _ fun m hm => (hd.1 i m hm).2.1)
        (fun i _ => by rw [hp.2.2.2.2 i]; exact mem_makeKSub_of_mask k _ 2 _ fun m hm => (hd.1 i m hm).2.2)
    · exact sub_le_ker_Phi_smul_helper k (pP2 k) hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
        (witnessTripleP2 0) (fun m hm => ⟨fun _ hi => by omega, hw.1 m hm⟩)
  · dsimp only [M2]
    apply le_antisymm
    · exact ker_Phi_smul_le_helper k (pP2 k)
        (fun i hi => by rw [hp.2.2.1 i]; exact mem_makeKSub_of_mask k _ 5 _ fun m hm => (hd.2.1 i hi m hm).1)
        (fun i hi => by rw [hp.2.2.2.1 i]; exact mem_makeKSub_of_mask k _ 5 _ fun m hm => (hd.2.1 i hi m hm).2.1)
        (fun i hi => by rw [hp.2.2.2.2 i]; exact mem_makeKSub_of_mask k _ 5 _ fun m hm => (hd.2.1 i hi m hm).2.2)
    · exact sub_le_ker_Phi_smul_helper k (pP2 k) hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
        (witnessTripleP2 1) hw.2.1
  · dsimp only [M2]
    apply le_antisymm
    · exact ker_Phi_smul_le_helper k (pP2 k)
        (fun i hi => by rw [hp.2.2.1 i]; exact mem_makeKSub_of_mask k _ 6 _ fun m hm => (hd.2.2.1 i hi m hm).1)
        (fun i hi => by rw [hp.2.2.2.1 i]; exact mem_makeKSub_of_mask k _ 6 _ fun m hm => (hd.2.2.1 i hi m hm).2.1)
        (fun i hi => by rw [hp.2.2.2.2 i]; exact mem_makeKSub_of_mask k _ 6 _ fun m hm => (hd.2.2.1 i hi m hm).2.2)
    · exact sub_le_ker_Phi_smul_helper k (pP2 k) hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2
        (witnessTripleP2 2) hw.2.2
  · rw [show M2 k (0 + 1 + 1 + 1) = M2 k 3 from rfl, show M2 k (0 + 1 + 1 + 1 + 1) = M2 k 4 from rfl, M2_4]
    dsimp only [M2]
    apply le_antisymm
    · exact ker_Phi_smul_le_helper k (pP2 k)
        (fun i hi => by rw [hp.2.2.1 i]; exact mem_makeKSub_of_mask k _ 8 _ fun m hm => (hd.2.2.2 i hi m hm).1)
        (fun i hi => by rw [hp.2.2.2.1 i]; exact mem_makeKSub_of_mask k _ 8 _ fun m hm => (hd.2.2.2 i hi m hm).2.1)
        (fun i hi => by rw [hp.2.2.2.2 i]; exact mem_makeKSub_of_mask k _ 8 _ fun m hm => (hd.2.2.2 i hi m hm).2.2)
    · rw [makeA4Sub_eight_eq_bot]; exact bot_le
  · rw [M2_ge4 k (r + 4) (by omega), M2_ge4 k (r + 5) (by omega), Submodule.smul_bot]

private lemma ker_Phi_pow_smul (r : ℕ) :
    (RingHom.ker (Phi k).toRingHom ^ r) • (⊤ : Submodule (A4 k) (P1 k)) = M1 k r ∧
    (RingHom.ker (Phi k).toRingHom ^ r) • (⊤ : Submodule (A4 k) (P2 k)) = M2 k r := by
  have : (RingHom.ker (Phi k).toRingHom).IsTwoSided :=
    ⟨fun {a} b ha => by rw [RingHom.mem_ker] at ha ⊢; rw [map_mul, ha, zero_mul]⟩
  induction r with
  | zero =>
    exact ⟨by rw [Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul]
              dsimp only [M1]
              exact (makeA4Sub_zero_eq_top_of_span k (uP1 k) (upq_span_submodules k).1).symm,
           by rw [Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul]
              dsimp only [M2]
              exact (makeA4Sub_zero_eq_top_of_span k (pP2 k) (upq_span_submodules k).2.1).symm⟩
  | succ r ih =>
    exact ⟨by rw [Ideal.IsTwoSided.pow_succ, Submodule.mul_smul, ih.1, ker_Phi_smul_M1],
           by rw [Ideal.IsTwoSided.pow_succ, Submodule.mul_smul, ih.2, ker_Phi_smul_M2]⟩

private lemma jacobson_eq_ker_Phi :
    Ring.jacobson (A4 k) = RingHom.ker (Phi k).toRingHom := by
  apply le_antisymm
  · exact jacobson_le_ker_Phi k
  · have hpow4 : RingHom.ker (Phi k).toRingHom ^ 4 = ⊥ := by
      rw [eq_bot_iff]
      intro a ha
      rw [Submodule.mem_bot]
      have hp1 : a * toAlg k e1Mask = 0 := by
        have h1 : (⟨toAlg k e1Mask, (e_idem_alg k).1⟩ : P1 k) ∈ (⊤ : Submodule (A4 k) (P1 k)) := Submodule.mem_top
        have h2 := Submodule.smul_mem_smul ha h1
        rw [(ker_Phi_pow_smul k 4).1, M1_ge4 k 4 le_rfl, Submodule.mem_bot] at h2
        exact congrArg Subtype.val h2
      have hp2 : a * toAlg k e2Mask = 0 := by
        have h1 : (⟨toAlg k e2Mask, (e_idem_alg k).2.1⟩ : P2 k) ∈ (⊤ : Submodule (A4 k) (P2 k)) := Submodule.mem_top
        have h2 := Submodule.smul_mem_smul ha h1
        rw [(ker_Phi_pow_smul k 4).2, M2_ge4 k 4 le_rfl, Submodule.mem_bot] at h2
        exact congrArg Subtype.val h2
      have hp3 : a * toAlg k e3Mask = 0 := by
        have h1 : (⟨toAlg k x32Mask * toAlg k e2Mask, by
            change (toAlg k x32Mask * toAlg k e2Mask) * toAlg k e2Mask = _
            rw [mul_assoc, (e_idem_alg k).2.1]⟩ : P2 k) ∈ (⊤ : Submodule (A4 k) (P2 k)) := Submodule.mem_top
        have h2 := Submodule.smul_mem_smul ha h1
        rw [(ker_Phi_pow_smul k 4).2, M2_ge4 k 4 le_rfl, Submodule.mem_bot] at h2
        have h3 := congrArg (fun z : P2 k => z.1 * toAlg k x23Mask) h2
        change a * (toAlg k x32Mask * toAlg k e2Mask) * toAlg k x23Mask = 0 * toAlg k x23Mask at h3
        rw [zero_mul, mul_assoc, (e_idem_alg k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
            (e_idem_alg k).2.2.2.2.2.2.2.2.2.2.2.1] at h3
        exact h3
      have hsum : a * (toAlg k e1Mask + toAlg k e2Mask + toAlg k e3Mask) = 0 := by
        rw [mul_add, mul_add, hp1, hp2, hp3, add_zero, add_zero]
      rwa [(e_idem_alg k).2.2.2.1, mul_one] at hsum
    intro x hx
    rw [← Ideal.jacobson_bot]
    unfold Ideal.jacobson
    rw [Ideal.mem_sInf]
    rintro M ⟨_, hM⟩
    by_contra hxM
    have hM' := Ideal.isMaximal_iff.mp hM
    have h1 : (1 : A4 k) ∈ Ideal.span {x} ⊔ M :=
      hM'.2 (Ideal.span {x} ⊔ M) x le_sup_right hxM
        (Submodule.mem_sup_left (Ideal.subset_span (Set.mem_singleton x)))
    obtain ⟨s, y, hyM, hsxy⟩ := Ideal.mem_span_singleton_sup.mp h1
    have hsx4 : (s * x) ^ 4 = 0 := by
      have hsx : s * x ∈ RingHom.ker (Phi k).toRingHom :=
        (RingHom.ker (Phi k).toRingHom).mul_mem_left s hx
      have : (RingHom.ker (Phi k).toRingHom).IsTwoSided :=
        ⟨fun {a} b ha => by rw [RingHom.mem_ker] at ha ⊢; rw [map_mul, ha, zero_mul]⟩
      have hmem : (s * x) ^ 4 ∈ RingHom.ker (Phi k).toRingHom ^ 4 := by
        change (s * x) ^ (3 + 1) ∈ RingHom.ker (Phi k).toRingHom ^ (3 + 1)
        rw [pow_succ', Ideal.IsTwoSided.pow_succ]
        refine Ideal.mul_mem_mul hsx ?_
        change (s * x) ^ (2 + 1) ∈ RingHom.ker (Phi k).toRingHom ^ (2 + 1)
        rw [pow_succ', Ideal.IsTwoSided.pow_succ]
        refine Ideal.mul_mem_mul hsx ?_
        change (s * x) ^ (1 + 1) ∈ RingHom.ker (Phi k).toRingHom ^ (1 + 1)
        rw [pow_succ', Ideal.IsTwoSided.pow_succ, pow_one, Submodule.pow_one]
        exact Ideal.mul_mem_mul hsx hsx
      rw [hpow4, Submodule.mem_bot] at hmem
      exact hmem
    have hy1 : y = 1 - s * x := eq_sub_of_add_eq' (by simpa [smul_eq_mul] using hsxy)
    have h1_mem : (1 : A4 k) ∈ M := by
      have hprod : (1 + s * x + (s * x) ^ 2 + (s * x) ^ 3) * (1 - s * x) = 1 := by
        have hsq : (s * x) ^ 2 = (s * x) * (s * x) := sq _
        have hcu : (s * x) ^ 3 = (s * x) * ((s * x) * (s * x)) := by rw [pow_succ', hsq]
        have hqu : (s * x) ^ 4 = (s * x) * ((s * x) * ((s * x) * (s * x))) := by rw [pow_succ', hcu]
        calc (1 + s * x + (s * x) ^ 2 + (s * x) ^ 3) * (1 - s * x)
            = 1 - (s * x) ^ 4 := by
              rw [hsq, hcu, hqu]
              simp only [mul_sub, add_mul, mul_one, one_mul, mul_assoc]
              abel
          _ = 1 := by rw [hsx4, sub_zero]
      rw [← hprod, ← hy1]
      exact M.mul_mem_left _ hyM
    exact hM'.1 h1_mem

private lemma jacobson_loewy_length :
    Ring.jacobson (A4 k) ^ 4 = ⊥ ∧ Ring.jacobson (A4 k) ^ 3 ≠ ⊥ := by
  rw [jacobson_eq_ker_Phi k]
  refine ⟨?_, ?_⟩
  · rw [eq_bot_iff]
    intro a ha
    rw [Submodule.mem_bot]
    have hp1 := Submodule.smul_mem_smul ha (Submodule.mem_top : (⟨toAlg k e1Mask, (e_idem_alg k).1⟩ : P1 k) ∈ ⊤)
    rw [(ker_Phi_pow_smul k 4).1, M1_ge4 k 4 le_rfl, Submodule.mem_bot] at hp1
    have hp2 := Submodule.smul_mem_smul ha (Submodule.mem_top : (⟨toAlg k e2Mask, (e_idem_alg k).2.1⟩ : P2 k) ∈ ⊤)
    rw [(ker_Phi_pow_smul k 4).2, M2_ge4 k 4 le_rfl, Submodule.mem_bot] at hp2
    have hp3 := Submodule.smul_mem_smul ha (Submodule.mem_top :
      (⟨toAlg k x32Mask * toAlg k e2Mask, by change (toAlg k x32Mask * toAlg k e2Mask) * toAlg k e2Mask = _; rw [mul_assoc, (e_idem_alg k).2.1]⟩ : P2 k) ∈ ⊤)
    rw [(ker_Phi_pow_smul k 4).2, M2_ge4 k 4 le_rfl, Submodule.mem_bot] at hp3
    have h1 : a * toAlg k e1Mask = 0 := congrArg Subtype.val hp1
    have h2 : a * toAlg k e2Mask = 0 := congrArg Subtype.val hp2
    have h3 : a * toAlg k e3Mask = 0 := by
      have h3' := congrArg (fun z : P2 k => z.1 * toAlg k x23Mask) hp3
      change a * (toAlg k x32Mask * toAlg k e2Mask) * toAlg k x23Mask = 0 * toAlg k x23Mask at h3'
      rwa [zero_mul, mul_assoc, (e_idem_alg k).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
          (e_idem_alg k).2.2.2.2.2.2.2.2.2.2.2.1] at h3'
    have hsum : a * (toAlg k e1Mask + toAlg k e2Mask + toAlg k e3Mask) = 0 := by
      rw [mul_add, mul_add, h1, h2, h3, add_zero, add_zero]
    rwa [(e_idem_alg k).2.2.2.1, mul_one] at hsum
  · intro h3
    have hz : toAlg k zMask ∈ RingHom.ker (Phi k).toRingHom := by
      rw [ker_Phi_eq_span k]; exact Ideal.subset_span (by simp)
    have hv2 : toAlg k v2Mask ∈ RingHom.ker (Phi k).toRingHom := by
      rw [ker_Phi_eq_span k]; exact Ideal.subset_span (by simp)
    have hv1 : toAlg k v1Mask ∈ RingHom.ker (Phi k).toRingHom := by
      rw [ker_Phi_eq_span k]; exact Ideal.subset_span (by simp)
    have hprod : toAlg k zMask * toAlg k v2Mask * toAlg k v1Mask ∈ RingHom.ker (Phi k).toRingHom ^ 3 := by
      have : (RingHom.ker (Phi k).toRingHom).IsTwoSided :=
        ⟨fun {a} b ha => by rw [RingHom.mem_ker] at ha ⊢; rw [map_mul, ha, zero_mul]⟩
      rw [Ideal.IsTwoSided.pow_succ, Ideal.IsTwoSided.pow_succ, Submodule.pow_one, mul_assoc]
      exact Ideal.mul_mem_mul hz (Ideal.mul_mem_mul hv2 hv1)
    rw [h3, Submodule.mem_bot] at hprod
    have hact : (toAlg k zMask * toAlg k v2Mask * toAlg k v1Mask) • uP1 k 0 = uP1 k 7 := by
      rw [mul_assoc, mul_smul, mul_smul]
      have hu := u_mul_basis_tbl k
      have hstep1 : (toAlg k v1Mask) • uP1 k 0 = uP1 k 2 := by
        rw [hu.2.2.1 0]
        have heq : uV1Tbl.get 0 = 1#8 <<< (⟨2, by decide⟩ : Fin 8).val := by decide
        rw [heq, sum_if_getLsbD_single (uP1 k) ⟨2, by decide⟩]; rfl
      have hstep2 : (toAlg k v2Mask) • uP1 k 2 = uP1 k 4 := by
        rw [hu.2.2.2.1 2]
        have heq : uV2Tbl.get 2 = 1#8 <<< (⟨4, by decide⟩ : Fin 8).val := by decide
        rw [heq, sum_if_getLsbD_single (uP1 k) ⟨4, by decide⟩]; rfl
      have hstep3 : (toAlg k zMask) • uP1 k 4 = uP1 k 7 := by
        rw [hu.2.2.2.2 4]
        have heq : uZTbl.get 4 = 1#8 <<< (⟨7, by decide⟩ : Fin 8).val := by decide
        rw [heq, sum_if_getLsbD_single (uP1 k) ⟨7, by decide⟩]; rfl
      rw [hstep1, hstep2, hstep3]
    rw [hprod, zero_smul] at hact
    have hne : uP1 k 7 ≠ 0 := by
      intro h0
      have h0' := congrArg (fun z : P1 k => z.1.coeff (permTable 0)) h0
      have hu7 : (uP1 k 7).1 = toAlg k 0xffffff#24 := rfl
      rw [hu7, toAlg_coeff] at h0'
      have hb0 : (0xffffff#24 : BitVec 24).getLsbD 0 = true := by decide
      change (if (0xffffff#24 : BitVec 24).getLsbD 0 = true then (1 : k) else 0) = (0 : A4 k).coeff (permTable 0) at h0'
      rw [hb0, if_pos rfl] at h0'
      simp at h0'
    exact hne hact.symm

-- Loewy layer equivalence builders
private noncomputable def coordFun {P : Type*} [AddCommGroup P] [Module k P]
    (b : Module.Basis (Fin 8) k P) (mask : BitVec 8) : P →ₗ[k] k where
  toFun x := ∑ i : Fin 8, if mask.getLsbD i.val then b.repr x i else 0
  map_add' x y := by
    simp only [map_add, Finsupp.coe_add, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  map_smul' c x := by
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp

private lemma dot8_single (mask : BitVec 8) (i : Fin 8) :
    dot8 mask (1#8 <<< i.val) = mask.getLsbD i.val := by
  revert mask i; decide

private lemma coordFun_basis {P : Type*} [AddCommGroup P] [Module k P]
    (b : Module.Basis (Fin 8) k P) (mask : BitVec 8) (i : Fin 8) :
    coordFun k b mask (b i) = if dot8 mask (1#8 <<< i.val) then (1 : k) else 0 := by
  unfold coordFun
  simp only [LinearMap.coe_mk, AddHom.coe_mk, Module.Basis.repr_self, Finsupp.single_apply, dot8_single]
  have hterm : ∀ j : Fin 8,
      (if mask.getLsbD j.val then (if i = j then (1 : k) else 0) else 0) =
      if j = i then (if mask.getLsbD i.val then (1 : k) else 0) else 0 := by
    intro j
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  simp_rw [hterm]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hij; simp [hij]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma xorBoolLoop_dot8Loop (n : ℕ) (mask tblMask : BitVec 8) :
    xorBoolLoop n (fun i => if hi : i < 8 then mask.getLsbD i && tblMask.getLsbD i else false) =
      dot8Loop n mask tblMask := by
  induction n with
  | zero => rfl
  | succ n ih =>
    dsimp only [xorBoolLoop, dot8Loop]
    rw [ih]
    by_cases hn : n < 8
    · rw [dif_pos hn]
    · rw [dif_neg hn]
      have hm : mask.getLsbD n = false := BitVec.getLsbD_of_ge _ n (by omega)
      simp [hm]

private lemma coordFun_sum_tbl {P : Type*} [AddCommGroup P] [Module k P]
    (b : Module.Basis (Fin 8) k P) (mask tblMask : BitVec 8) :
    coordFun k b mask (∑ m : Fin 8, if tblMask.getLsbD m.val then b m else 0) =
      if dot8 mask tblMask then (1 : k) else 0 := by
  rw [map_sum]
  have hsum : (∑ m : Fin 8, coordFun k b mask (if tblMask.getLsbD m.val then b m else 0)) =
      ∑ m : Fin 8, if (if hm : m.val < 8 then mask.getLsbD m.val && tblMask.getLsbD m.val else false) then (1 : k) else 0 := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [dif_pos m.isLt]
    by_cases hm : tblMask.getLsbD m.val
    · rw [if_pos hm, coordFun_basis, dot8_single, hm, Bool.and_true]
    · rw [if_neg hm, map_zero, Bool.eq_false_iff.mpr hm, Bool.and_false, if_neg Bool.false_ne_true]
  rw [hsum]
  exact (sum_if_bool_eq_xor (k := k) (1 : k) 8 le_rfl _).trans (by rw [xorBoolLoop_dot8Loop 8 mask tblMask])

private noncomputable def makeKSub_basis {P : Type*} [AddCommGroup P] [Module k P]
    (b : Module.Basis (Fin 8) k P) (cut : ℕ) :
    Module.Basis { i : Fin 8 // cut ≤ i.val } k (makeKSub k b cut) :=
  Module.Basis.span (b.linearIndependent.comp Subtype.val Subtype.coe_injective)

private lemma makeKSub_basis_apply {P : Type*} [AddCommGroup P] [Module k P]
    (b : Module.Basis (Fin 8) k P) (cut : ℕ) (i : { i : Fin 8 // cut ≤ i.val }) :
    (makeKSub_basis k b cut i).1 = b i.1 :=
  congrArg Subtype.val (Module.Basis.span_apply (b.linearIndependent.comp Subtype.val Subtype.coe_injective) i)

private lemma finrank_makeA4Sub_quot {P : Type*}
    [AddCommGroup P] [Module (A4 k) P] [Module k P] [IsScalarTower k (A4 k) P]
    (v : Fin 8 → P) (b : Module.Basis (Fin 8) k P) (hbv : v = ⇑b) {c0 c1 : ℕ} (_hc : c0 ≤ c1)
    {htau0 hc40 htau1 hc41}
    (hle : makeA4Sub k v c1 htau1 hc41 ≤ makeA4Sub k v c0 htau0 hc40) :
    Module.finrank k (↥(makeA4Sub k v c0 htau0 hc40) ⧸
        (makeA4Sub k v c1 htau1 hc41).comap (makeA4Sub k v c0 htau0 hc40).subtype) +
      Fintype.card { i : Fin 8 // c1 ≤ i.val } =
      Fintype.card { i : Fin 8 // c0 ≤ i.val } := by
  subst hbv
  let M0 := makeA4Sub k b c0 htau0 hc40
  let M1 := makeA4Sub k b c1 htau1 hc41
  have : Module.Finite k ↥(M0.restrictScalars k) := Module.Finite.of_basis (makeKSub_basis k b c0)
  have hq := Submodule.finrank_quotient_add_finrank ((M1.restrictScalars k).comap (M0.restrictScalars k).subtype)
  have heq1 : Module.finrank k ↥(M0.restrictScalars k) = Fintype.card { i : Fin 8 // c0 ≤ i.val } :=
    Module.finrank_eq_card_basis (makeKSub_basis k b c0)
  have heq2 : Module.finrank k ↥(M1.restrictScalars k) = Fintype.card { i : Fin 8 // c1 ≤ i.val } :=
    Module.finrank_eq_card_basis (makeKSub_basis k b c1)
  have hcomap : ((M1.restrictScalars k).comap (M0.restrictScalars k).subtype) ≃ₗ[k] ↥(M1.restrictScalars k) :=
    Submodule.comapSubtypeEquivOfLe hle
  rw [hcomap.finrank_eq, heq1, heq2] at hq
  exact hq

-- Helper: transport loewyLayer A P r to M_r / M_{r+1}
private noncomputable def loewyLayer_equiv_sub {P : Type*}
    [AddCommGroup P] [Module (A4 k) P]
    {r : ℕ} {M0 M1 : Submodule (A4 k) P}
    (hr : (Ring.jacobson (A4 k) ^ r) • (⊤ : Submodule (A4 k) P) = M0)
    (hr1 : (Ring.jacobson (A4 k) ^ (r + 1)) • (⊤ : Submodule (A4 k) P) = M1) :
    OMA.S_mo_379026.loewyLayer (A4 k) P r ≃ₗ[A4 k] ↥M0 ⧸ M1.comap M0.subtype :=
  Submodule.Quotient.equiv
    (((Ring.jacobson (A4 k) ^ (r + 1)) • (⊤ : Submodule (A4 k) P)).comap _)
    (M1.comap M0.subtype)
    (LinearEquiv.ofEq _ _ hr)
    (by
      ext ⟨y, hy⟩
      simp only [Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_coe,
        Submodule.coe_subtype]
      constructor
      · rintro ⟨⟨x, hx⟩, hx1, heq⟩
        have hxy : x = y := congrArg Subtype.val heq
        rw [← hxy, ← hr1]; exact hx1
      · intro hy1
        refine ⟨⟨y, hr.symm ▸ hy⟩, ?_, rfl⟩
        rwa [hr1])

private lemma makeA4Sub_span_eq_top {P : Type*}
    [AddCommGroup P] [Module (A4 k) P] [Module k P] [IsScalarTower k (A4 k) P]
    (v : Fin 8 → P) (cut : ℕ) {htau hc4} :
    Submodule.span k (Set.range (fun i : { i : Fin 8 // cut ≤ i.val } =>
        (⟨v i.1, Submodule.subset_span ⟨i, rfl⟩⟩ : makeA4Sub k v cut htau hc4))) = ⊤ := by
  let M0 := makeA4Sub k v cut htau hc4
  let vM0 : { i : Fin 8 // cut ≤ i.val } → ↥M0 := fun i => ⟨v i.1, Submodule.subset_span ⟨i, rfl⟩⟩
  have hmem : ∀ y (hy : y ∈ makeKSub k v cut), (⟨y, hy⟩ : ↥M0) ∈ Submodule.span k (Set.range vM0) := by
    intro y hy
    rw [makeKSub] at hy
    induction hy using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨⟨i, hi⟩, rfl⟩ := hm
      exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
    | zero => exact zero_mem _
    | add _ _ hx' hy' ihx ihy =>
      exact (Submodule.span k (Set.range vM0)).add_mem (ihx hx') (ihy hy')
    | smul c _ hx' ihx =>
      exact (Submodule.span k (Set.range vM0)).smul_mem c (ihx hx')
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ _
  exact hmem x hx

private noncomputable def layer_S1_builder {P : Type*}
    [AddCommGroup P] [Module (A4 k) P] [Module k P] [IsScalarTower k (A4 k) P]
    (v : Fin 8 → P) (b : Module.Basis (Fin 8) k P) (hbv : v = ⇑b)
    {c0 c1 : ℕ} (hc : c0 ≤ c1)
    {htau0 hc40 htau1 hc41}
    (tauTbl c4Tbl : Vector (BitVec 8) 8)
    (htau : ∀ i : Fin 8, (MonoidAlgebra.single (permTable ⟨6, by decide⟩) (1 : k)) • v i =
      ∑ m : Fin 8, if (tauTbl.get i).getLsbD m.val then v m else 0)
    (hc4 : ∀ i : Fin 8, (MonoidAlgebra.single (permTable ⟨9, by decide⟩) (1 : k)) • v i =
      ∑ m : Fin 8, if (c4Tbl.get i).getLsbD m.val then v m else 0)
    (mask : BitVec 8)
    (heq : ∀ i : Fin 8, c0 ≤ i.val →
      dot8 mask (tauTbl.get i) = dot8 mask (1#8 <<< i.val) ∧
      dot8 mask (c4Tbl.get i) = dot8 mask (1#8 <<< i.val))
    (hvan : ∀ i : Fin 8, c1 ≤ i.val → dot8 mask (1#8 <<< i.val) = false)
    (i0 : Fin 8) (hi0 : c0 ≤ i0.val) (hi0_hit : dot8 mask (1#8 <<< i0.val) = true)
    (hcard : Fintype.card { i : Fin 8 // c0 ≤ i.val } = Fintype.card { i : Fin 8 // c1 ≤ i.val } + 1) :
    (↥(makeA4Sub k v c0 htau0 hc40) ⧸
      (makeA4Sub k v c1 htau1 hc41).comap (makeA4Sub k v c0 htau0 hc40).subtype) ≃ₗ[A4 k] S1 k := by
  let M0 := makeA4Sub k v c0 htau0 hc40
  let M1 := makeA4Sub k v c1 htau1 hc41
  have : Module.Finite k ↥(makeKSub k b c0) := Module.Finite.of_basis (makeKSub_basis k b c0)
  let eM0 : ↥(makeKSub k b c0) ≃ₗ[k] ↥M0 :=
    { toFun := fun x => ⟨x.1, by change x.1 ∈ makeKSub k v c0; rw [hbv]; exact x.2⟩
      invFun := fun x => ⟨x.1, by change x.1 ∈ makeKSub k b c0; rw [← hbv]; exact x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : Module.Finite k ↥M0 := Module.Finite.equiv eM0
  have : Module.Finite k (↥M0 ⧸ M1.comap M0.subtype) :=
    Module.Finite.quotient k ((M1.comap M0.subtype).restrictScalars k)
  have : Module.Finite k (S1 k) := Module.Finite.equiv (S1Equiv k).symm
  let vM0 : { i : Fin 8 // c0 ≤ i.val } → ↥M0 := fun i => ⟨v i.1, Submodule.subset_span ⟨i, rfl⟩⟩
  let f_k : ↥M0 →ₗ[k] S1 k := {
    toFun := fun x => ⟨coordFun k b mask x.1⟩
    map_add' := fun x y => by apply S1_val_inj k; exact (coordFun k b mask).map_add x.1 y.1
    map_smul' := fun c x => by apply S1_val_inj k; exact (coordFun k b mask).map_smul c x.1
  }
  have hf_A4 : ∀ (a : A4 k) (x : ↥M0), f_k (a • x) = a • f_k x := by
    refine linearMap_of_gens k f_k vM0 (makeA4Sub_span_eq_top k v c0) ?_ ?_
    · intro ⟨i, hi⟩
      apply S1_val_inj k
      rw [smul_S1_val, aug_single, one_mul]
      dsimp only [f_k, LinearMap.coe_mk, AddHom.coe_mk, vM0]
      rw [Submodule.coe_smul, htau i]; simp_rw [hbv]
      rw [coordFun_sum_tbl, coordFun_basis, (heq i hi).1]
    · intro ⟨i, hi⟩
      apply S1_val_inj k
      rw [smul_S1_val, aug_single, one_mul]
      dsimp only [f_k, LinearMap.coe_mk, AddHom.coe_mk, vM0]
      rw [Submodule.coe_smul, hc4 i]; simp_rw [hbv]
      rw [coordFun_sum_tbl, coordFun_basis, (heq i hi).2]
  let f_A4 : ↥M0 →ₗ[A4 k] S1 k := {
    toFun := f_k
    map_add' := f_k.map_add
    map_smul' := hf_A4
  }
  have hzero : ∀ y ∈ makeKSub k v c1, coordFun k b mask y = 0 := by
    intro y hy
    rw [makeKSub] at hy
    induction hy using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨⟨i, hi⟩, rfl⟩ := hm
      rw [hbv, coordFun_basis, hvan i hi]; simp
    | zero => simp
    | add _ _ _ _ ih1 ih2 => rw [map_add, ih1, ih2, add_zero]
    | smul c _ _ ih => rw [map_smul, ih, smul_zero]
  have hker : M1.comap M0.subtype ≤ LinearMap.ker f_A4 := by
    intro ⟨x, hx⟩ hxm
    rw [LinearMap.mem_ker]
    apply S1_val_inj k
    exact hzero x hxm
  let q_A4 : (↥M0 ⧸ M1.comap M0.subtype) →ₗ[A4 k] S1 k :=
    Submodule.liftQ (M1.comap M0.subtype) f_A4 hker
  have hsurj : Function.Surjective q_A4 := by
    intro ⟨c⟩
    have hbi0 : v i0 ∈ M0 := show v i0 ∈ makeKSub k v c0 from by
      rw [makeKSub]; exact Submodule.subset_span ⟨⟨i0, hi0⟩, rfl⟩
    refine ⟨Submodule.Quotient.mk ⟨c • v i0, (M0.restrictScalars k).smul_mem c hbi0⟩, ?_⟩
    apply S1_val_inj k
    change coordFun k b mask (c • v i0) = c
    rw [map_smul, hbv, coordFun_basis, hi0_hit, if_pos rfl, smul_eq_mul, mul_one]
  have hfin : Module.finrank k (↥M0 ⧸ M1.comap M0.subtype) = Module.finrank k (S1 k) := by
    have hle : M1 ≤ M0 := makeA4Sub_mono k v hc
    have hq : Module.finrank k (↥M0 ⧸ M1.comap M0.subtype) +
        Fintype.card { i : Fin 8 // c1 ≤ i.val } =
        Fintype.card { i : Fin 8 // c0 ≤ i.val } :=
      finrank_makeA4Sub_quot k v b hbv hc hle
    rw [hcard] at hq
    rw [finrank_S1 k]
    omega
  have hinj : Function.Injective q_A4 :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr
      (show Function.Surjective (q_A4.restrictScalars k) from hsurj)
  exact LinearEquiv.ofBijective q_A4 ⟨hinj, hsurj⟩

private noncomputable def layer_S2_builder {P : Type*}
    [AddCommGroup P] [Module (A4 k) P] [Module k P] [IsScalarTower k (A4 k) P]
    (v : Fin 8 → P) (b : Module.Basis (Fin 8) k P) (hbv : v = ⇑b)
    {c0 c1 : ℕ} (hc : c0 ≤ c1)
    {htau0 hc40 htau1 hc41}
    (tauTbl c4Tbl : Vector (BitVec 8) 8)
    (htau : ∀ i : Fin 8, (MonoidAlgebra.single (permTable ⟨6, by decide⟩) (1 : k)) • v i =
      ∑ m : Fin 8, if (tauTbl.get i).getLsbD m.val then v m else 0)
    (hc4 : ∀ i : Fin 8, (MonoidAlgebra.single (permTable ⟨9, by decide⟩) (1 : k)) • v i =
      ∑ m : Fin 8, if (c4Tbl.get i).getLsbD m.val then v m else 0)
    (m0 m1 : BitVec 8)
    (heq : ∀ i : Fin 8, c0 ≤ i.val →
      dot8 m0 (tauTbl.get i) = dot8 m0 (1#8 <<< i.val) ∧
      dot8 m1 (tauTbl.get i) = xor (dot8 m0 (1#8 <<< i.val)) (dot8 m1 (1#8 <<< i.val)) ∧
      dot8 m0 (c4Tbl.get i) = dot8 m1 (1#8 <<< i.val) ∧
      dot8 m1 (c4Tbl.get i) = dot8 m0 (1#8 <<< i.val))
    (hvan : ∀ i : Fin 8, c1 ≤ i.val →
      dot8 m0 (1#8 <<< i.val) = false ∧ dot8 m1 (1#8 <<< i.val) = false)
    (i0 : Fin 8) (hi0 : c0 ≤ i0.val)
    (hi0_hit : dot8 m0 (1#8 <<< i0.val) = true ∨ dot8 m1 (1#8 <<< i0.val) = true)
    (hcard : Fintype.card { i : Fin 8 // c0 ≤ i.val } = Fintype.card { i : Fin 8 // c1 ≤ i.val } + 2) :
    (↥(makeA4Sub k v c0 htau0 hc40) ⧸
      (makeA4Sub k v c1 htau1 hc41).comap (makeA4Sub k v c0 htau0 hc40).subtype) ≃ₗ[A4 k] S2 k := by
  let M0 := makeA4Sub k v c0 htau0 hc40
  let M1 := makeA4Sub k v c1 htau1 hc41
  have : Module.Finite k ↥(makeKSub k b c0) := Module.Finite.of_basis (makeKSub_basis k b c0)
  let eM0 : ↥(makeKSub k b c0) ≃ₗ[k] ↥M0 :=
    { toFun := fun x => ⟨x.1, by change x.1 ∈ makeKSub k v c0; rw [hbv]; exact x.2⟩
      invFun := fun x => ⟨x.1, by change x.1 ∈ makeKSub k b c0; rw [← hbv]; exact x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : Module.Finite k ↥M0 := Module.Finite.equiv eM0
  have : Module.Finite k (↥M0 ⧸ M1.comap M0.subtype) :=
    Module.Finite.quotient k ((M1.comap M0.subtype).restrictScalars k)
  have : Module.Finite k (S2 k) := Module.Finite.equiv (eS2 k).symm
  let vM0 : { i : Fin 8 // c0 ≤ i.val } → ↥M0 := fun i => ⟨v i.1, Submodule.subset_span ⟨i, rfl⟩⟩
  let f_k : ↥M0 →ₗ[k] S2 k := {
    toFun := fun x => (eS2 k).symm ![coordFun k b m0 x.1, coordFun k b m1 x.1]
    map_add' := fun x y => by
      rw [← map_add]; congr 1; ext j; fin_cases j <;> simp [map_add]
    map_smul' := fun c x => by
      rw [← map_smul]; congr 1; ext j; fin_cases j <;> simp [map_smul]
  }
  have hinv6 : invIdx ⟨6, by decide⟩ = ⟨6, by decide⟩ := by decide
  have h6_0 : toS3Table ⟨6, by decide⟩ 0 = 0 := by decide
  have h6_2 : toS3Table ⟨6, by decide⟩ 2 = 1 := by decide
  have hinv9 : invIdx ⟨9, by decide⟩ = ⟨18, by decide⟩ := by decide
  have h18_0 : toS3Table ⟨18, by decide⟩ 0 = 2 := by decide
  have h18_2 : toS3Table ⟨18, by decide⟩ 2 = 0 := by decide
  have hf_A4 : ∀ (a : A4 k) (x : ↥M0), f_k (a • x) = a • f_k x := by
    refine linearMap_of_gens k f_k vM0 (makeA4Sub_span_eq_top k v c0) ?_ ?_
    · intro ⟨i, hi⟩
      dsimp only [f_k, LinearMap.coe_mk, AddHom.coe_mk, vM0]
      rw [Submodule.coe_smul, htau i]; simp_rw [hbv]
      rw [coordFun_sum_tbl, coordFun_sum_tbl,
          coordFun_basis, coordFun_basis, (heq i hi).1, (heq i hi).2.1]
      apply (eS2 k).injective
      rw [LinearEquiv.apply_symm_apply, smul_single_S2]
      have hx_add : ∀ a b : Bool, (if xor a b then (1 : k) else 0) =
          (if a then (1 : k) else 0) + (if b then (1 : k) else 0) := by
        intro a b; cases a <;> cases b <;> simp [one_add_one_k]
      ext j
      fin_cases j
      · change _ = ((rep2Fun k (permTable ⟨6, by decide⟩)) ((eS2 k).symm _)).1 0
        dsimp only [eS2, rep2Fun]
        simp only [toS3_inv_permTable, hinv6, h6_0, LinearEquiv.coe_symm_mk,
          LinearMap.coe_mk, AddHom.coe_mk, Subtype.coe_mk, Matrix.cons_val_zero]
        rfl
      · change _ = ((rep2Fun k (permTable ⟨6, by decide⟩)) ((eS2 k).symm _)).1 2
        dsimp only [eS2, rep2Fun]
        simp only [toS3_inv_permTable, hinv6, h6_2, LinearEquiv.coe_symm_mk,
          LinearMap.coe_mk, AddHom.coe_mk, Subtype.coe_mk, Matrix.cons_val_one, Matrix.cons_val_zero,
          hx_add]
        rfl
    · intro ⟨i, hi⟩
      dsimp only [f_k, LinearMap.coe_mk, AddHom.coe_mk, vM0]
      rw [Submodule.coe_smul, hc4 i]; simp_rw [hbv]
      rw [coordFun_sum_tbl, coordFun_sum_tbl,
          coordFun_basis, coordFun_basis, (heq i hi).2.2.1, (heq i hi).2.2.2]
      apply (eS2 k).injective
      rw [LinearEquiv.apply_symm_apply, smul_single_S2]
      ext j
      fin_cases j
      · change _ = ((rep2Fun k (permTable ⟨9, by decide⟩)) ((eS2 k).symm _)).1 0
        dsimp only [eS2, rep2Fun]
        simp only [toS3_inv_permTable, hinv9, h18_0, LinearEquiv.coe_symm_mk,
          LinearMap.coe_mk, AddHom.coe_mk, Subtype.coe_mk, Matrix.cons_val_one,
          Matrix.cons_val_zero]
        rfl
      · change _ = ((rep2Fun k (permTable ⟨9, by decide⟩)) ((eS2 k).symm _)).1 2
        dsimp only [eS2, rep2Fun]
        simp only [toS3_inv_permTable, hinv9, h18_2, LinearEquiv.coe_symm_mk,
          LinearMap.coe_mk, AddHom.coe_mk, Subtype.coe_mk, Matrix.cons_val_zero]
        rfl
  let f_A4 : ↥M0 →ₗ[A4 k] S2 k := {
    toFun := f_k
    map_add' := f_k.map_add
    map_smul' := hf_A4
  }
  have hzero : ∀ y ∈ makeKSub k v c1, coordFun k b m0 y = 0 ∧ coordFun k b m1 y = 0 := by
    intro y hy
    rw [makeKSub] at hy
    induction hy using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨⟨i, hi⟩, rfl⟩ := hm
      rw [hbv, coordFun_basis, coordFun_basis, (hvan i hi).1, (hvan i hi).2]
      simp
    | zero => simp
    | add _ _ _ _ ih1 ih2 => simp [map_add, ih1.1, ih1.2, ih2.1, ih2.2]
    | smul c _ _ ih => simp [map_smul, ih.1, ih.2]
  have hker : M1.comap M0.subtype ≤ LinearMap.ker f_A4 := by
    intro ⟨x, hx⟩ hxm
    rw [LinearMap.mem_ker]
    change (eS2 k).symm ![coordFun k b m0 x, coordFun k b m1 x] = 0
    have h0 := hzero x hxm
    rw [h0.1, h0.2]
    have hz : ![ (0 : k), 0 ] = 0 := by ext j; fin_cases j <;> rfl
    rw [hz, map_zero]
  let q_A4 : (↥M0 ⧸ M1.comap M0.subtype) →ₗ[A4 k] S2 k :=
    Submodule.liftQ (M1.comap M0.subtype) f_A4 hker
  have hsurj : Function.Surjective q_A4 := by
    have hne : LinearMap.range q_A4 ≠ ⊥ := by
      intro hbot
      have hbi0 : v i0 ∈ M0 := show v i0 ∈ makeKSub k v c0 from by
        rw [makeKSub]; exact Submodule.subset_span ⟨⟨i0, hi0⟩, rfl⟩
      have hm : q_A4 (Submodule.Quotient.mk ⟨v i0, hbi0⟩) ∈ LinearMap.range q_A4 :=
        LinearMap.mem_range.mpr ⟨Submodule.Quotient.mk ⟨v i0, hbi0⟩, rfl⟩
      rw [hbot, Submodule.mem_bot] at hm
      have hm' := congrArg (eS2 k) hm
      rw [Submodule.liftQ_apply] at hm'
      change (eS2 k) ((eS2 k).symm ![coordFun k b m0 (v i0), coordFun k b m1 (v i0)]) = (eS2 k) 0 at hm'
      rw [LinearEquiv.apply_symm_apply, map_zero] at hm'
      rcases hi0_hit with h | h
      · have hv := congrFun hm' 0; simp [hbv, coordFun_basis, h] at hv
      · have hv := congrFun hm' 1; simp [hbv, coordFun_basis, h] at hv
    have htop : LinearMap.range q_A4 = ⊤ :=
      ((isSimpleModule_iff (A4 k) (S2 k)).mp (isSimple_S2 k)).eq_bot_or_eq_top _ |>.resolve_left hne
    intro y
    have hy : y ∈ LinearMap.range q_A4 := by rw [htop]; trivial
    exact LinearMap.mem_range.mp hy
  have hfin : Module.finrank k (↥M0 ⧸ M1.comap M0.subtype) = Module.finrank k (S2 k) := by
    have hle : M1 ≤ M0 := makeA4Sub_mono k v hc
    have hq : Module.finrank k (↥M0 ⧸ M1.comap M0.subtype) +
        Fintype.card { i : Fin 8 // c1 ≤ i.val } =
        Fintype.card { i : Fin 8 // c0 ≤ i.val } :=
      finrank_makeA4Sub_quot k v b hbv hc hle
    rw [hcard] at hq
    rw [finrank_S2 k]
    omega
  have hinj : Function.Injective q_A4 :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr
      (show Function.Surjective (q_A4.restrictScalars k) from hsurj)
  exact LinearEquiv.ofBijective q_A4 ⟨hinj, hsurj⟩

private lemma p1_r0_dot8 :
    (∀ i : Fin 8, dot8 0x01#8 (uTauTbl.get i) = dot8 0x01#8 (1#8 <<< i.val) ∧ dot8 0x01#8 (uC4Tbl.get i) = dot8 0x01#8 (1#8 <<< i.val)) ∧
    (∀ i : Fin 8, 1 ≤ i.val → dot8 0x01#8 (1#8 <<< i.val) = false) := by
  decide

private lemma p1_r1_dot8 :
    (∀ i : Fin 8, 1 ≤ i.val → dot8 0x02#8 (uTauTbl.get i) = dot8 0x02#8 (1#8 <<< i.val) ∧ dot8 0x02#8 (uC4Tbl.get i) = dot8 0x02#8 (1#8 <<< i.val)) ∧
    (∀ i : Fin 8, 1 ≤ i.val → dot8 0x09#8 (uTauTbl.get i) = dot8 0x09#8 (1#8 <<< i.val) ∧
      dot8 0x0c#8 (uTauTbl.get i) = xor (dot8 0x09#8 (1#8 <<< i.val)) (dot8 0x0c#8 (1#8 <<< i.val)) ∧
      dot8 0x09#8 (uC4Tbl.get i) = dot8 0x0c#8 (1#8 <<< i.val) ∧ dot8 0x0c#8 (uC4Tbl.get i) = dot8 0x09#8 (1#8 <<< i.val)) ∧
    (∀ i : Fin 8, 4 ≤ i.val → dot8 0x02#8 (1#8 <<< i.val) = false ∧ dot8 0x09#8 (1#8 <<< i.val) = false ∧ dot8 0x0c#8 (1#8 <<< i.val) = false) := by
  decide

private lemma p1_r2_dot8 :
    (∀ i : Fin 8, 4 ≤ i.val → dot8 0x1d#8 (uTauTbl.get i) = dot8 0x1d#8 (1#8 <<< i.val) ∧ dot8 0x1d#8 (uC4Tbl.get i) = dot8 0x1d#8 (1#8 <<< i.val)) ∧
    (∀ i : Fin 8, 4 ≤ i.val → dot8 0x42#8 (uTauTbl.get i) = dot8 0x42#8 (1#8 <<< i.val) ∧
      dot8 0x60#8 (uTauTbl.get i) = xor (dot8 0x42#8 (1#8 <<< i.val)) (dot8 0x60#8 (1#8 <<< i.val)) ∧
      dot8 0x42#8 (uC4Tbl.get i) = dot8 0x60#8 (1#8 <<< i.val) ∧ dot8 0x60#8 (uC4Tbl.get i) = dot8 0x42#8 (1#8 <<< i.val)) ∧
    (∀ i : Fin 8, 7 ≤ i.val → dot8 0x1d#8 (1#8 <<< i.val) = false ∧ dot8 0x42#8 (1#8 <<< i.val) = false ∧ dot8 0x60#8 (1#8 <<< i.val) = false) := by
  decide

private lemma p1_r3_dot8 :
    (∀ i : Fin 8, 7 ≤ i.val → dot8 0xff#8 (uTauTbl.get i) = dot8 0xff#8 (1#8 <<< i.val) ∧ dot8 0xff#8 (uC4Tbl.get i) = dot8 0xff#8 (1#8 <<< i.val)) ∧
    (∀ i : Fin 8, 8 ≤ i.val → dot8 0xff#8 (1#8 <<< i.val) = false) := by
  decide

private lemma p2_r0_dot8 :
    (∀ i : Fin 8, dot8 0x02#8 (pTauTbl.get i) = dot8 0x02#8 (1#8 <<< i.val) ∧
      dot8 0x01#8 (pTauTbl.get i) = xor (dot8 0x02#8 (1#8 <<< i.val)) (dot8 0x01#8 (1#8 <<< i.val)) ∧
      dot8 0x02#8 (pC4Tbl.get i) = dot8 0x01#8 (1#8 <<< i.val) ∧ dot8 0x01#8 (pC4Tbl.get i) = dot8 0x02#8 (1#8 <<< i.val)) ∧
    (∀ i : Fin 8, 2 ≤ i.val → dot8 0x02#8 (1#8 <<< i.val) = false ∧ dot8 0x01#8 (1#8 <<< i.val) = false) := by
  decide

private lemma p2_r1_dot8 :
    (∀ i : Fin 8, 2 ≤ i.val → dot8 0x19#8 (pTauTbl.get i) = dot8 0x19#8 (1#8 <<< i.val) ∧ dot8 0x19#8 (pC4Tbl.get i) = dot8 0x19#8 (1#8 <<< i.val)) ∧
    (∀ i : Fin 8, 2 ≤ i.val → dot8 0x0b#8 (pTauTbl.get i) = dot8 0x0b#8 (1#8 <<< i.val) ∧
      dot8 0x14#8 (pTauTbl.get i) = xor (dot8 0x0b#8 (1#8 <<< i.val)) (dot8 0x14#8 (1#8 <<< i.val)) ∧
      dot8 0x0b#8 (pC4Tbl.get i) = dot8 0x14#8 (1#8 <<< i.val) ∧ dot8 0x14#8 (pC4Tbl.get i) = dot8 0x0b#8 (1#8 <<< i.val)) ∧
    (∀ i : Fin 8, 5 ≤ i.val → dot8 0x19#8 (1#8 <<< i.val) = false ∧ dot8 0x0b#8 (1#8 <<< i.val) = false ∧ dot8 0x14#8 (1#8 <<< i.val) = false) := by
  decide

private lemma p2_r2_dot8 :
    (∀ i : Fin 8, 5 ≤ i.val → dot8 0x3b#8 (pTauTbl.get i) = dot8 0x3b#8 (1#8 <<< i.val) ∧ dot8 0x3b#8 (pC4Tbl.get i) = dot8 0x3b#8 (1#8 <<< i.val)) ∧
    (∀ i : Fin 8, 6 ≤ i.val → dot8 0x3b#8 (1#8 <<< i.val) = false) := by
  decide

private lemma p2_r3_dot8 :
    (∀ i : Fin 8, 6 ≤ i.val → dot8 0xa9#8 (pTauTbl.get i) = dot8 0xa9#8 (1#8 <<< i.val) ∧
      dot8 0x4d#8 (pTauTbl.get i) = xor (dot8 0xa9#8 (1#8 <<< i.val)) (dot8 0x4d#8 (1#8 <<< i.val)) ∧
      dot8 0xa9#8 (pC4Tbl.get i) = dot8 0x4d#8 (1#8 <<< i.val) ∧ dot8 0x4d#8 (pC4Tbl.get i) = dot8 0xa9#8 (1#8 <<< i.val)) ∧
    (∀ i : Fin 8, 8 ≤ i.val → dot8 0xa9#8 (1#8 <<< i.val) = false ∧ dot8 0x4d#8 (1#8 <<< i.val) = false) := by
  decide

private noncomputable def layer_S1S2_builder {P : Type*}
    [AddCommGroup P] [Module (A4 k) P] [Module k P] [IsScalarTower k (A4 k) P]
    (v : Fin 8 → P) (b : Module.Basis (Fin 8) k P) (hbv : v = ⇑b)
    {c0 c1 : ℕ} (hc : c0 ≤ c1)
    {htau0 hc40 htau1 hc41}
    (tauTbl c4Tbl : Vector (BitVec 8) 8)
    (htau : ∀ i : Fin 8, (MonoidAlgebra.single (permTable ⟨6, by decide⟩) (1 : k)) • v i =
      ∑ m : Fin 8, if (tauTbl.get i).getLsbD m.val then v m else 0)
    (hc4 : ∀ i : Fin 8, (MonoidAlgebra.single (permTable ⟨9, by decide⟩) (1 : k)) • v i =
      ∑ m : Fin 8, if (c4Tbl.get i).getLsbD m.val then v m else 0)
    (ms1 m0 m1 : BitVec 8)
    (heq1 : ∀ i : Fin 8, c0 ≤ i.val →
      dot8 ms1 (tauTbl.get i) = dot8 ms1 (1#8 <<< i.val) ∧
      dot8 ms1 (c4Tbl.get i) = dot8 ms1 (1#8 <<< i.val))
    (heq2 : ∀ i : Fin 8, c0 ≤ i.val →
      dot8 m0 (tauTbl.get i) = dot8 m0 (1#8 <<< i.val) ∧
      dot8 m1 (tauTbl.get i) = xor (dot8 m0 (1#8 <<< i.val)) (dot8 m1 (1#8 <<< i.val)) ∧
      dot8 m0 (c4Tbl.get i) = dot8 m1 (1#8 <<< i.val) ∧
      dot8 m1 (c4Tbl.get i) = dot8 m0 (1#8 <<< i.val))
    (hvan : ∀ i : Fin 8, c1 ≤ i.val →
      dot8 ms1 (1#8 <<< i.val) = false ∧ dot8 m0 (1#8 <<< i.val) = false ∧ dot8 m1 (1#8 <<< i.val) = false)
    (w0 w1 w2 : BitVec 8)
    (hw :
      (∀ i : Fin 8, i.val < c0 → w0.getLsbD i.val = false ∧ w1.getLsbD i.val = false ∧ w2.getLsbD i.val = false) ∧
      dot8 ms1 w0 = true ∧ dot8 m0 w0 = false ∧ dot8 m1 w0 = false ∧
      dot8 ms1 w1 = false ∧ dot8 m0 w1 = true ∧ dot8 m1 w1 = false ∧
      dot8 ms1 w2 = false ∧ dot8 m0 w2 = false ∧ dot8 m1 w2 = true)
    (hcard : Fintype.card { i : Fin 8 // c0 ≤ i.val } = Fintype.card { i : Fin 8 // c1 ≤ i.val } + 3) :
    (↥(makeA4Sub k v c0 htau0 hc40) ⧸
      (makeA4Sub k v c1 htau1 hc41).comap (makeA4Sub k v c0 htau0 hc40).subtype) ≃ₗ[A4 k] S1 k × S2 k := by
  let M0 := makeA4Sub k v c0 htau0 hc40
  let M1 := makeA4Sub k v c1 htau1 hc41
  have : Module.Finite k ↥(makeKSub k b c0) := Module.Finite.of_basis (makeKSub_basis k b c0)
  let eM0 : ↥(makeKSub k b c0) ≃ₗ[k] ↥M0 :=
    { toFun := fun x => ⟨x.1, by change x.1 ∈ makeKSub k v c0; rw [hbv]; exact x.2⟩
      invFun := fun x => ⟨x.1, by change x.1 ∈ makeKSub k b c0; rw [← hbv]; exact x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : Module.Finite k ↥M0 := Module.Finite.equiv eM0
  have : Module.Finite k (↥M0 ⧸ M1.comap M0.subtype) :=
    Module.Finite.quotient k ((M1.comap M0.subtype).restrictScalars k)
  have : Module.Finite k (S1 k) := Module.Finite.equiv (S1Equiv k).symm
  have : Module.Finite k (S2 k) := Module.Finite.equiv (eS2 k).symm
  let vM0 : { i : Fin 8 // c0 ≤ i.val } → ↥M0 := fun i => ⟨v i.1, Submodule.subset_span ⟨i, rfl⟩⟩
  let f1_k : ↥M0 →ₗ[k] S1 k := {
    toFun := fun x => ⟨coordFun k b ms1 x.1⟩
    map_add' := fun x y => by apply S1_val_inj k; exact (coordFun k b ms1).map_add x.1 y.1
    map_smul' := fun c x => by apply S1_val_inj k; exact (coordFun k b ms1).map_smul c x.1
  }
  have hf1_A4 : ∀ (a : A4 k) (x : ↥M0), f1_k (a • x) = a • f1_k x := by
    refine linearMap_of_gens k f1_k vM0 (makeA4Sub_span_eq_top k v c0) ?_ ?_
    · intro ⟨i, hi⟩
      apply S1_val_inj k; rw [smul_S1_val, aug_single, one_mul]
      dsimp only [f1_k, LinearMap.coe_mk, AddHom.coe_mk, vM0]
      rw [Submodule.coe_smul, htau i]; simp_rw [hbv]
      rw [coordFun_sum_tbl, coordFun_basis, (heq1 i hi).1]
    · intro ⟨i, hi⟩
      apply S1_val_inj k; rw [smul_S1_val, aug_single, one_mul]
      dsimp only [f1_k, LinearMap.coe_mk, AddHom.coe_mk, vM0]
      rw [Submodule.coe_smul, hc4 i]; simp_rw [hbv]
      rw [coordFun_sum_tbl, coordFun_basis, (heq1 i hi).2]
  let f2_k : ↥M0 →ₗ[k] S2 k := {
    toFun := fun x => (eS2 k).symm ![coordFun k b m0 x.1, coordFun k b m1 x.1]
    map_add' := fun x y => by rw [← map_add]; congr 1; ext j; fin_cases j <;> simp [map_add]
    map_smul' := fun c x => by rw [← map_smul]; congr 1; ext j; fin_cases j <;> simp [map_smul]
  }
  have hinv6 : invIdx ⟨6, by decide⟩ = ⟨6, by decide⟩ := by decide
  have h6_0 : toS3Table ⟨6, by decide⟩ 0 = 0 := by decide
  have h6_2 : toS3Table ⟨6, by decide⟩ 2 = 1 := by decide
  have hinv9 : invIdx ⟨9, by decide⟩ = ⟨18, by decide⟩ := by decide
  have h18_0 : toS3Table ⟨18, by decide⟩ 0 = 2 := by decide
  have h18_2 : toS3Table ⟨18, by decide⟩ 2 = 0 := by decide
  have hf2_A4 : ∀ (a : A4 k) (x : ↥M0), f2_k (a • x) = a • f2_k x := by
    refine linearMap_of_gens k f2_k vM0 (makeA4Sub_span_eq_top k v c0) ?_ ?_
    · intro ⟨i, hi⟩
      dsimp only [f2_k, LinearMap.coe_mk, AddHom.coe_mk, vM0]
      rw [Submodule.coe_smul, htau i]; simp_rw [hbv]
      rw [coordFun_sum_tbl, coordFun_sum_tbl,
          coordFun_basis, coordFun_basis, (heq2 i hi).1, (heq2 i hi).2.1]
      apply (eS2 k).injective
      rw [LinearEquiv.apply_symm_apply, smul_single_S2]
      have hx_add : ∀ a b : Bool, (if xor a b then (1 : k) else 0) =
          (if a then (1 : k) else 0) + (if b then (1 : k) else 0) := by
        intro a b; cases a <;> cases b <;> simp [one_add_one_k]
      ext j
      fin_cases j
      · change _ = ((rep2Fun k (permTable ⟨6, by decide⟩)) ((eS2 k).symm _)).1 0
        dsimp only [eS2, rep2Fun]
        simp only [toS3_inv_permTable, hinv6, h6_0, LinearEquiv.coe_symm_mk,
          LinearMap.coe_mk, AddHom.coe_mk, Subtype.coe_mk, Matrix.cons_val_zero]
        rfl
      · change _ = ((rep2Fun k (permTable ⟨6, by decide⟩)) ((eS2 k).symm _)).1 2
        dsimp only [eS2, rep2Fun]
        simp only [toS3_inv_permTable, hinv6, h6_2, LinearEquiv.coe_symm_mk,
          LinearMap.coe_mk, AddHom.coe_mk, Subtype.coe_mk, Matrix.cons_val_one, Matrix.cons_val_zero,
          hx_add]
        rfl
    · intro ⟨i, hi⟩
      dsimp only [f2_k, LinearMap.coe_mk, AddHom.coe_mk, vM0]
      rw [Submodule.coe_smul, hc4 i]; simp_rw [hbv]
      rw [coordFun_sum_tbl, coordFun_sum_tbl,
          coordFun_basis, coordFun_basis, (heq2 i hi).2.2.1, (heq2 i hi).2.2.2]
      apply (eS2 k).injective
      rw [LinearEquiv.apply_symm_apply, smul_single_S2]
      ext j
      fin_cases j
      · change _ = ((rep2Fun k (permTable ⟨9, by decide⟩)) ((eS2 k).symm _)).1 0
        dsimp only [eS2, rep2Fun]
        simp only [toS3_inv_permTable, hinv9, h18_0, LinearEquiv.coe_symm_mk,
          LinearMap.coe_mk, AddHom.coe_mk, Subtype.coe_mk, Matrix.cons_val_one,
          Matrix.cons_val_zero]
        rfl
      · change _ = ((rep2Fun k (permTable ⟨9, by decide⟩)) ((eS2 k).symm _)).1 2
        dsimp only [eS2, rep2Fun]
        simp only [toS3_inv_permTable, hinv9, h18_2, LinearEquiv.coe_symm_mk,
          LinearMap.coe_mk, AddHom.coe_mk, Subtype.coe_mk, Matrix.cons_val_zero]
        rfl
  let f1_A4 : ↥M0 →ₗ[A4 k] S1 k := { toFun := f1_k, map_add' := f1_k.map_add, map_smul' := hf1_A4 }
  let f2_A4 : ↥M0 →ₗ[A4 k] S2 k := { toFun := f2_k, map_add' := f2_k.map_add, map_smul' := hf2_A4 }
  let f_A4 : ↥M0 →ₗ[A4 k] S1 k × S2 k := LinearMap.prod f1_A4 f2_A4
  have hzero : ∀ y ∈ makeKSub k v c1, coordFun k b ms1 y = 0 ∧ coordFun k b m0 y = 0 ∧ coordFun k b m1 y = 0 := by
    intro y hy
    rw [makeKSub] at hy
    induction hy using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨⟨i, hi⟩, rfl⟩ := hm
      rw [hbv, coordFun_basis, coordFun_basis, coordFun_basis, (hvan i hi).1, (hvan i hi).2.1, (hvan i hi).2.2]
      simp
    | zero => simp
    | add _ _ _ _ ih1 ih2 => simp [map_add, ih1.1, ih1.2.1, ih1.2.2, ih2.1, ih2.2.1, ih2.2.2]
    | smul c _ _ ih => simp [map_smul, ih.1, ih.2.1, ih.2.2]
  have hker : M1.comap M0.subtype ≤ LinearMap.ker f_A4 := by
    intro ⟨x, hx⟩ hxm
    rw [LinearMap.mem_ker]
    have hc0 := hzero x hxm
    apply Prod.ext
    · apply S1_val_inj k; exact hc0.1
    · change (eS2 k).symm ![coordFun k b m0 x, coordFun k b m1 x] = 0
      rw [hc0.2.1, hc0.2.2]
      have hz : ![(0 : k), 0] = 0 := by ext j; fin_cases j <;> rfl
      rw [hz, map_zero]
  let q_A4 : (↥M0 ⧸ M1.comap M0.subtype) →ₗ[A4 k] S1 k × S2 k :=
    Submodule.liftQ (M1.comap M0.subtype) f_A4 hker
  have hsurj : Function.Surjective q_A4 := by
    intro ⟨⟨c⟩, y⟩
    let d0 := eS2 k y 0
    let d1 := eS2 k y 1
    have hy_eq : y = (eS2 k).symm ![d0, d1] := by
      apply (eS2 k).injective; rw [LinearEquiv.apply_symm_apply]; ext j; fin_cases j <;> rfl
    let x0 : ↥M0 := ⟨∑ i : Fin 8, if w0.getLsbD i.val then v i else 0,
      mem_makeKSub_of_mask k v c0 w0 fun i hi => (hw.1 i hi).1⟩
    let x1 : ↥M0 := ⟨∑ i : Fin 8, if w1.getLsbD i.val then v i else 0,
      mem_makeKSub_of_mask k v c0 w1 fun i hi => (hw.1 i hi).2.1⟩
    let x2 : ↥M0 := ⟨∑ i : Fin 8, if w2.getLsbD i.val then v i else 0,
      mem_makeKSub_of_mask k v c0 w2 fun i hi => (hw.1 i hi).2.2⟩
    refine ⟨Submodule.Quotient.mk (c • x0 + d0 • x1 + d1 • x2), ?_⟩
    rw [Submodule.liftQ_apply]
    change (f_A4.restrictScalars k) (c • x0 + d0 • x1 + d1 • x2) = (⟨c⟩, y)
    rw [map_add, map_add, map_smul, map_smul, map_smul]
    apply Prod.ext
    · apply S1_val_inj k
      change c * coordFun k b ms1 x0.1 + d0 * coordFun k b ms1 x1.1 + d1 * coordFun k b ms1 x2.1 = c
      dsimp only [x0, x1, x2]; simp_rw [hbv]
      rw [coordFun_sum_tbl, coordFun_sum_tbl, coordFun_sum_tbl,
          hw.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.2.2.1]
      simp
    · change (c • f2_k x0 + d0 • f2_k x1 + d1 • f2_k x2) = y
      rw [hy_eq]
      apply (eS2 k).injective
      simp only [map_add, map_smul, LinearEquiv.apply_symm_apply, f2_k, LinearMap.coe_mk, AddHom.coe_mk]
      dsimp only [x0, x1, x2]; simp_rw [hbv]
      rw [coordFun_sum_tbl, coordFun_sum_tbl, coordFun_sum_tbl,
          coordFun_sum_tbl, coordFun_sum_tbl, coordFun_sum_tbl,
          hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1,
          hw.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2]
      ext j; fin_cases j <;> simp
  have hfin : Module.finrank k (↥M0 ⧸ M1.comap M0.subtype) = Module.finrank k (S1 k × S2 k) := by
    have hle : M1 ≤ M0 := makeA4Sub_mono k v hc
    have hq : Module.finrank k (↥M0 ⧸ M1.comap M0.subtype) +
        Fintype.card { i : Fin 8 // c1 ≤ i.val } =
        Fintype.card { i : Fin 8 // c0 ≤ i.val } :=
      finrank_makeA4Sub_quot k v b hbv hc hle
    rw [hcard] at hq
    rw [Module.finrank_prod, finrank_S1 k, finrank_S2 k]
    omega
  have hinj : Function.Injective q_A4 :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mpr
      (show Function.Surjective (q_A4.restrictScalars k) from hsurj)
  exact LinearEquiv.ofBijective q_A4 ⟨hinj, hsurj⟩

private lemma all_layers_P1_P2 :
    Nonempty (OMA.S_mo_379026.loewyLayer (A4 k) (P1 k) 0 ≃ₗ[A4 k] S1 k) ∧
    Nonempty (OMA.S_mo_379026.loewyLayer (A4 k) (P1 k) 1 ≃ₗ[A4 k] S1 k × S2 k) ∧
    Nonempty (OMA.S_mo_379026.loewyLayer (A4 k) (P1 k) 2 ≃ₗ[A4 k] S1 k × S2 k) ∧
    Nonempty (OMA.S_mo_379026.loewyLayer (A4 k) (P1 k) 3 ≃ₗ[A4 k] S1 k) ∧
    (Ring.jacobson (A4 k) ^ 4) • (⊤ : Submodule (A4 k) (P1 k)) = ⊥ ∧
    Nonempty (OMA.S_mo_379026.loewyLayer (A4 k) (P2 k) 0 ≃ₗ[A4 k] S2 k) ∧
    Nonempty (OMA.S_mo_379026.loewyLayer (A4 k) (P2 k) 1 ≃ₗ[A4 k] S1 k × S2 k) ∧
    Nonempty (OMA.S_mo_379026.loewyLayer (A4 k) (P2 k) 2 ≃ₗ[A4 k] S1 k) ∧
    Nonempty (OMA.S_mo_379026.loewyLayer (A4 k) (P2 k) 3 ≃ₗ[A4 k] S2 k) ∧
    (Ring.jacobson (A4 k) ^ 4) • (⊤ : Submodule (A4 k) (P2 k)) = ⊥ := by
  have hjpow : ∀ r, (Ring.jacobson (A4 k) ^ r) • (⊤ : Submodule (A4 k) (P1 k)) = M1 k r ∧
      (Ring.jacobson (A4 k) ^ r) • (⊤ : Submodule (A4 k) (P2 k)) = M2 k r := by
    intro r; rw [jacobson_eq_ker_Phi k]; exact ker_Phi_pow_smul k r
  have hu := u_mul_basis_tbl k
  have hp := p_mul_basis_tbl k
  have hc01 : Fintype.card { i : Fin 8 // 0 ≤ i.val } = Fintype.card { i : Fin 8 // 1 ≤ i.val } + 1 := by decide
  have hc14 : Fintype.card { i : Fin 8 // 1 ≤ i.val } = Fintype.card { i : Fin 8 // 4 ≤ i.val } + 3 := by decide
  have hc47 : Fintype.card { i : Fin 8 // 4 ≤ i.val } = Fintype.card { i : Fin 8 // 7 ≤ i.val } + 3 := by decide
  have hc78 : Fintype.card { i : Fin 8 // 7 ≤ i.val } = Fintype.card { i : Fin 8 // 8 ≤ i.val } + 1 := by decide
  have hc02 : Fintype.card { i : Fin 8 // 0 ≤ i.val } = Fintype.card { i : Fin 8 // 2 ≤ i.val } + 2 := by decide
  have hc25 : Fintype.card { i : Fin 8 // 2 ≤ i.val } = Fintype.card { i : Fin 8 // 5 ≤ i.val } + 3 := by decide
  have hc56 : Fintype.card { i : Fin 8 // 5 ≤ i.val } = Fintype.card { i : Fin 8 // 6 ≤ i.val } + 1 := by decide
  have hc68 : Fintype.card { i : Fin 8 // 6 ≤ i.val } = Fintype.card { i : Fin 8 // 8 ≤ i.val } + 2 := by decide
  have hu0 := (hjpow 0).1; dsimp only [M1] at hu0
  have hu1 := (hjpow 1).1; dsimp only [M1] at hu1
  have hu2 := (hjpow 2).1; dsimp only [M1] at hu2
  have hu3 := (hjpow 3).1; dsimp only [M1] at hu3
  have hu4 := (hjpow 4).1; rw [M1_4] at hu4
  have hp0 := (hjpow 0).2; dsimp only [M2] at hp0
  have hp1 := (hjpow 1).2; dsimp only [M2] at hp1
  have hp2 := (hjpow 2).2; dsimp only [M2] at hp2
  have hp3 := (hjpow 3).2; dsimp only [M2] at hp3
  have hp4 := (hjpow 4).2; rw [M2_4] at hp4
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩, ?_, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩, ⟨?_⟩, ?_⟩
  · exact (loewyLayer_equiv_sub k hu0 hu1).trans
      (layer_S1_builder k (uP1 k) (uBasis k) (uBasis_coe k).symm (by omega) uTauTbl uC4Tbl hu.1 hu.2.1
        0x01#8 (fun i _ => p1_r0_dot8.1 i) p1_r0_dot8.2 0 (by omega) (by decide) hc01)
  · exact (loewyLayer_equiv_sub k hu1 hu2).trans
      (layer_S1S2_builder k (uP1 k) (uBasis k) (uBasis_coe k).symm (by omega) uTauTbl uC4Tbl hu.1 hu.2.1
        0x02#8 0x09#8 0x0c#8 p1_r1_dot8.1 p1_r1_dot8.2.1 p1_r1_dot8.2.2
        0x2#8 0xc#8 0x4#8 (by decide) hc14)
  · exact (loewyLayer_equiv_sub k hu2 hu3).trans
      (layer_S1S2_builder k (uP1 k) (uBasis k) (uBasis_coe k).symm (by omega) uTauTbl uC4Tbl hu.1 hu.2.1
        0x1d#8 0x42#8 0x60#8 p1_r2_dot8.1 p1_r2_dot8.2.1 p1_r2_dot8.2.2
        0x10#8 0x60#8 0x20#8 (by decide) hc47)
  · exact (loewyLayer_equiv_sub k hu3 hu4).trans
      (layer_S1_builder k (uP1 k) (uBasis k) (uBasis_coe k).symm (by omega) uTauTbl uC4Tbl hu.1 hu.2.1
        0xff#8 p1_r3_dot8.1 p1_r3_dot8.2 7 (by omega) (by decide) hc78)
  · rw [(hjpow 4).1, M1_ge4 k 4 le_rfl]
  · exact (loewyLayer_equiv_sub k hp0 hp1).trans
      (layer_S2_builder k (pP2 k) (pBasis k) (pBasis_coe k).symm (by omega) pTauTbl pC4Tbl hp.1 hp.2.1
        0x02#8 0x01#8 (fun i _ => p2_r0_dot8.1 i) p2_r0_dot8.2 1 (by omega) (by decide) hc02)
  · exact (loewyLayer_equiv_sub k hp1 hp2).trans
      (layer_S1S2_builder k (pP2 k) (pBasis k) (pBasis_coe k).symm (by omega) pTauTbl pC4Tbl hp.1 hp.2.1
        0x19#8 0x0b#8 0x14#8 p2_r1_dot8.1 p2_r1_dot8.2.1 p2_r1_dot8.2.2
        0x14#8 0x1c#8 0x4#8 (by decide) hc25)
  · exact (loewyLayer_equiv_sub k hp2 hp3).trans
      (layer_S1_builder k (pP2 k) (pBasis k) (pBasis_coe k).symm (by omega) pTauTbl pC4Tbl hp.1 hp.2.1
        0x3b#8 p2_r2_dot8.1 p2_r2_dot8.2 5 (by omega) (by decide) hc56)
  · exact (loewyLayer_equiv_sub k hp3 hp4).trans
      (layer_S2_builder k (pP2 k) (pBasis k) (pBasis_coe k).symm (by omega) pTauTbl pC4Tbl hp.1 hp.2.1
        0xa9#8 0x4d#8 p2_r3_dot8.1 p2_r3_dot8.2 6 (by omega) (by decide) hc68)
  · rw [(hjpow 4).2, M2_ge4 k 4 le_rfl]

private lemma indecomp_of_simple_top {P : Type*}
    [AddCommGroup P] [Module (A4 k) P]
    {Q : Type*} [AddCommGroup Q] [Module (A4 k) Q]
    (hsimple : IsSimpleModule (A4 k) Q)
    (eQ : OMA.S_mo_379026.loewyLayer (A4 k) P 0 ≃ₗ[A4 k] Q)
    (hnil : (Ring.jacobson (A4 k) ^ 4) • (⊤ : Submodule (A4 k) P) = ⊥) :
    ∀ M N : Submodule (A4 k) P, M ⊔ N = ⊤ → M ⊓ N = ⊥ → M = ⊥ ∨ N = ⊥ := by
  have : (Ring.jacobson (A4 k)).IsTwoSided := by
    rw [jacobson_eq_ker_Phi k]
    exact ⟨fun {a} b ha => by rw [RingHom.mem_ker] at ha ⊢; rw [map_mul, ha, zero_mul]⟩
  let eTop : P ≃ₗ[A4 k] ↥((Ring.jacobson (A4 k) ^ 0) • (⊤ : Submodule (A4 k) P)) :=
    Submodule.topEquiv.symm.trans
      (LinearEquiv.ofEq ((Ring.jacobson (A4 k) ^ 0) • (⊤ : Submodule (A4 k) P)) ⊤
        (by rw [Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul])).symm
  let qSub : Submodule (A4 k) ↥((Ring.jacobson (A4 k) ^ 0) • (⊤ : Submodule (A4 k) P)) :=
    ((Ring.jacobson (A4 k) ^ (0 + 1)) • (⊤ : Submodule (A4 k) P)).comap
      ((Ring.jacobson (A4 k) ^ 0) • (⊤ : Submodule (A4 k) P)).subtype
  let pi : P →ₗ[A4 k] Q := eQ.toLinearMap.comp ((Submodule.mkQ qSub).comp eTop.toLinearMap)
  have hpi_surj : Function.Surjective pi :=
    eQ.surjective.comp ((Submodule.mkQ_surjective qSub).comp eTop.surjective)
  have hker_pi : LinearMap.ker pi = Ring.jacobson (A4 k) • (⊤ : Submodule (A4 k) P) := by
    ext x
    simp only [pi, LinearMap.mem_ker, LinearMap.coe_comp, LinearEquiv.coe_coe,
      Function.comp_apply, LinearEquiv.map_eq_zero_iff, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, qSub, Submodule.mem_comap, Submodule.coe_subtype]
    change ((eTop x : P) ∈ (Ring.jacobson (A4 k) ^ 1) • (⊤ : Submodule (A4 k) P)) ↔
      x ∈ Ring.jacobson (A4 k) • (⊤ : Submodule (A4 k) P)
    have hval : (eTop x : P) = x := rfl
    rw [hval, Submodule.pow_one]
  have hsup_eq_top : ∀ X : Submodule (A4 k) P,
      X ⊔ Ring.jacobson (A4 k) • (⊤ : Submodule (A4 k) P) = ⊤ → X = ⊤ := by
    intro X hX
    have hpow : ∀ r : ℕ, X ⊔ (Ring.jacobson (A4 k) ^ r) • (⊤ : Submodule (A4 k) P) = ⊤ := by
      intro r
      induction r with
      | zero => rw [Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul]; exact sup_top_eq X
      | succ r ih =>
        rw [Ideal.IsTwoSided.pow_succ]
        have hstep : (Ring.jacobson (A4 k) ^ r) • (⊤ : Submodule (A4 k) P) =
            (Ring.jacobson (A4 k) ^ r) • (X ⊔ Ring.jacobson (A4 k) • (⊤ : Submodule (A4 k) P)) := by
          rw [hX]
        rw [Submodule.smul_sup, ← Submodule.mul_smul] at hstep
        have hcomm : Ring.jacobson (A4 k) ^ r * Ring.jacobson (A4 k) =
            Ring.jacobson (A4 k) * Ring.jacobson (A4 k) ^ r := by
          clear hstep ih
          induction r with
          | zero =>
            have htopJ : (⊤ : Ideal (A4 k)) * Ring.jacobson (A4 k) = Ring.jacobson (A4 k) :=
              le_antisymm Ideal.mul_le_right fun x hx => by
                rw [← one_mul x]; exact Ideal.mul_mem_mul Submodule.mem_top hx
            have hJtop : Ring.jacobson (A4 k) * (⊤ : Ideal (A4 k)) = Ring.jacobson (A4 k) :=
              le_antisymm Ideal.mul_le_left fun x hx => by
                rw [← mul_one x]; exact Ideal.mul_mem_mul hx Submodule.mem_top
            rw [Submodule.pow_zero, Ideal.one_eq_top, htopJ, hJtop]
          | succ m ihm =>
            rw [Ideal.IsTwoSided.pow_succ, mul_assoc, ihm, ← mul_assoc]
        rw [hcomm] at hstep
        have h1 : (Ring.jacobson (A4 k) ^ r) • X ≤ X := Submodule.smul_le_right
        have h2 : (Ring.jacobson (A4 k) ^ r) • (⊤ : Submodule (A4 k) P) ≤
            X ⊔ (Ring.jacobson (A4 k) * Ring.jacobson (A4 k) ^ r) • (⊤ : Submodule (A4 k) P) := by
          rw [hstep]
          exact sup_le_sup_right h1 _
        rw [← top_le_iff]
        nth_rw 1 [← ih]
        exact sup_le le_sup_left h2
    have h4 := hpow 4
    rwa [hnil, sup_bot_eq] at h4
  intro M N hsup hinf
  have himg : Submodule.map pi M ⊔ Submodule.map pi N = ⊤ := by
    rw [← Submodule.map_sup, hsup, Submodule.map_top, LinearMap.range_eq_top.mpr hpi_surj]
  have hbot_or_top := ((isSimpleModule_iff (A4 k) Q).mp hsimple).eq_bot_or_eq_top
  rcases hbot_or_top (Submodule.map pi M) with hMbot | hMtop
  · rcases hbot_or_top (Submodule.map pi N) with hNbot | hNtop
    · rw [hMbot, hNbot, bot_sup_eq] at himg
      have : IsSimpleOrder (Submodule (A4 k) Q) := (isSimpleModule_iff (A4 k) Q).mp hsimple
      exact absurd himg bot_ne_top
    · have hN_sup : N ⊔ LinearMap.ker pi = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have hx : pi x ∈ Submodule.map pi N := by rw [hNtop]; trivial
        obtain ⟨n, hn, hnx⟩ := hx
        have hdiff : x - n ∈ LinearMap.ker pi := by simp [LinearMap.mem_ker, hnx]
        have hmem : n + (x - n) ∈ N ⊔ LinearMap.ker pi :=
          (N ⊔ LinearMap.ker pi).add_mem (Submodule.mem_sup_left hn) (Submodule.mem_sup_right hdiff)
        simpa using hmem
      rw [hker_pi] at hN_sup
      have hNtop' := hsup_eq_top N hN_sup
      left; rw [← inf_top_eq M, ← hNtop']; exact hinf
  · have hM_sup : M ⊔ LinearMap.ker pi = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : pi x ∈ Submodule.map pi M := by rw [hMtop]; trivial
      obtain ⟨m, hm, hmx⟩ := hx
      have hdiff : x - m ∈ LinearMap.ker pi := by simp [LinearMap.mem_ker, hmx]
      have hmem : m + (x - m) ∈ M ⊔ LinearMap.ker pi :=
        (M ⊔ LinearMap.ker pi).add_mem (Submodule.mem_sup_left hm) (Submodule.mem_sup_right hdiff)
      simpa using hmem
    rw [hker_pi] at hM_sup
    have hMtop' := hsup_eq_top M hM_sup
    right; rw [← top_inf_eq N, ← hMtop']; exact hinf

private lemma non_iso_P1_P2 : IsEmpty (P1 k ≃ₗ[A4 k] P2 k) := by
  refine ⟨fun e => ?_⟩
  let top0_1 : ↥((Ring.jacobson (A4 k) ^ 0) • (⊤ : Submodule (A4 k) (P1 k))) ≃ₗ[A4 k] P1 k :=
    (LinearEquiv.ofEq ((Ring.jacobson (A4 k) ^ 0) • (⊤ : Submodule (A4 k) (P1 k))) ⊤
      (by rw [Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul])).trans Submodule.topEquiv
  let top0_2 : ↥((Ring.jacobson (A4 k) ^ 0) • (⊤ : Submodule (A4 k) (P2 k))) ≃ₗ[A4 k] P2 k :=
    (LinearEquiv.ofEq ((Ring.jacobson (A4 k) ^ 0) • (⊤ : Submodule (A4 k) (P2 k))) ⊤
      (by rw [Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul])).trans Submodule.topEquiv
  let e0 : ↥((Ring.jacobson (A4 k) ^ 0) • (⊤ : Submodule (A4 k) (P1 k))) ≃ₗ[A4 k]
      ↥((Ring.jacobson (A4 k) ^ 0) • (⊤ : Submodule (A4 k) (P2 k))) :=
    top0_1.trans (e.trans top0_2.symm)
  let f : OMA.S_mo_379026.loewyLayer (A4 k) (P1 k) 0 ≃ₗ[A4 k]
      OMA.S_mo_379026.loewyLayer (A4 k) (P2 k) 0 := by
    refine Submodule.Quotient.equiv _ _ e0 ?_
    ext ⟨y, hy⟩
    simp only [Submodule.mem_map, Submodule.mem_comap, LinearEquiv.coe_coe,
      Submodule.coe_subtype]
    constructor
    · rintro ⟨⟨x, hx⟩, hx1, heq⟩
      have hxy : e x = y := congrArg Subtype.val heq
      rw [← hxy]
      have hsmul : Submodule.map e.toLinearMap ((Ring.jacobson (A4 k) ^ 1) • (⊤ : Submodule (A4 k) (P1 k))) =
          (Ring.jacobson (A4 k) ^ 1) • (⊤ : Submodule (A4 k) (P2 k)) := by
        rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]
      rw [← hsmul]
      exact ⟨x, hx1, rfl⟩
    · intro hy1
      refine ⟨⟨e.symm y, by rw [Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul]; trivial⟩, ?_,
        Subtype.ext (by simp [e0, top0_1, top0_2])⟩
      have hsmul : Submodule.map e.symm.toLinearMap ((Ring.jacobson (A4 k) ^ 1) • (⊤ : Submodule (A4 k) (P2 k))) =
          (Ring.jacobson (A4 k) ^ 1) • (⊤ : Submodule (A4 k) (P1 k)) := by
        rw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range]
      rw [← hsmul]
      exact ⟨y, hy1, rfl⟩
  have h1 := all_layers_P1_P2 k
  obtain ⟨e1⟩ := h1.1
  obtain ⟨e2⟩ := h1.2.2.2.2.2.1
  let e12 : S1 k ≃ₗ[A4 k] S2 k := e1.symm.trans (f.trans e2)
  let e12_k : S1 k ≃ₗ[k] S2 k := {
    toFun := e12
    invFun := e12.symm
    left_inv := e12.left_inv
    right_inv := e12.right_inv
    map_add' := e12.map_add
    map_smul' := fun c x => by
      have hsc1 : ∀ m : S1 k, c • m = (algebraMap k (A4 k) c) • m := fun m => by
        rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
      have hsc2 : ∀ m : S2 k, c • m = (algebraMap k (A4 k) c) • m := fun m => by
        rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
      rw [hsc1 x, e12.map_smul, ← hsc2 (e12 x)]
      rfl
  }
  have hrank := e12_k.finrank_eq
  rw [finrank_S1 k, finrank_S2 k] at hrank
  exact absurd hrank (by decide)

private lemma lift_simple_from_PIM {S P T : Type*}
    [AddCommGroup S] [Module (A4 k) S] [IsSimpleModule (A4 k) S]
    [AddCommGroup P] [Module (A4 k) P]
    [AddCommGroup T] [Module (A4 k) T] [IsSimpleModule (A4 k) T]
    (g : P →ₗ[A4 k] S) (hg_ne : g ≠ 0)
    (hker : (Ring.jacobson (A4 k) ^ 1) • (⊤ : Submodule (A4 k) P) ≤ LinearMap.ker g)
    (eL : OMA.S_mo_379026.loewyLayer (A4 k) P 0 ≃ₗ[A4 k] T) :
    Nonempty (S ≃ₗ[A4 k] T) := by
  let eTop : ↥((Ring.jacobson (A4 k) ^ 0) • (⊤ : Submodule (A4 k) P)) ≃ₗ[A4 k] P :=
    (LinearEquiv.ofEq ((Ring.jacobson (A4 k) ^ 0) • (⊤ : Submodule (A4 k) P)) ⊤
      (by rw [Submodule.pow_zero, Ideal.one_eq_top, Submodule.top_smul])).trans Submodule.topEquiv
  let g0 : ↥((Ring.jacobson (A4 k) ^ 0) • (⊤ : Submodule (A4 k) P)) →ₗ[A4 k] S := g.comp eTop.toLinearMap
  have hg0_ker : ((Ring.jacobson (A4 k) ^ 1) • (⊤ : Submodule (A4 k) P)).comap
      ((Ring.jacobson (A4 k) ^ 0) • (⊤ : Submodule (A4 k) P)).subtype ≤ LinearMap.ker g0 := by
    intro ⟨y, hy⟩ hym
    rw [LinearMap.mem_ker]
    exact hker hym
  let q : OMA.S_mo_379026.loewyLayer (A4 k) P 0 →ₗ[A4 k] S := Submodule.liftQ _ g0 hg0_ker
  let h_map : T →ₗ[A4 k] S := q.comp eL.symm.toLinearMap
  have hh_ne : h_map ≠ 0 := by
    intro h0
    apply hg_ne
    ext p
    have hp0 := LinearMap.congr_fun h0 (eL (Submodule.Quotient.mk (eTop.symm p)))
    simpa [h_map, q, g0, eTop] using hp0
  have hbij := h_map.bijective_of_ne_zero hh_ne
  exact ⟨(LinearEquiv.ofBijective h_map hbij).symm⟩

private lemma simple_classification (S : Type*) [AddCommGroup S] [Module (A4 k) S]
    (hsimple : IsSimpleModule (A4 k) S) :
    Nonempty (S ≃ₗ[A4 k] S1 k) ∨ Nonempty (S ≃ₗ[A4 k] S2 k) := by
  have : IsSimpleModule (A4 k) S := hsimple
  have : Nontrivial S := IsSimpleModule.nontrivial (A4 k) S
  have hjS : ∀ a ∈ Ring.jacobson (A4 k), ∀ s : S, a • s = 0 := by
    intro a ha s
    have h1 := Ring.jacobson_smul_top_le (A4 k) S
    have hsm := h1 (Submodule.smul_mem_smul ha (Submodule.mem_top : s ∈ ⊤))
    rw [IsSimpleModule.jacobson_eq_bot, Submodule.mem_bot] at hsm
    exact hsm
  obtain ⟨x, hx0⟩ := exists_ne (0 : S)
  have hsum : toAlg k e1Mask • x + toAlg k e2Mask • x + toAlg k e3Mask • x = x := by
    rw [← add_smul, ← add_smul, (e_idem_alg k).2.2.2.1, one_smul]
  have hlayers := all_layers_P1_P2 k
  by_cases h1 : toAlg k e1Mask • x ≠ 0
  · left
    let g : P1 k →ₗ[A4 k] S := {
      toFun := fun p => p.1 • x
      map_add' := fun p q => add_smul p.1 q.1 x
      map_smul' := fun a p => mul_smul a p.1 x
    }
    have hg_ne : g ≠ 0 := by
      intro h0
      have hval := LinearMap.congr_fun h0 ⟨toAlg k e1Mask, (e_idem_alg k).1⟩
      exact h1 (by simpa [g] using hval)
    have hker : (Ring.jacobson (A4 k) ^ 1) • (⊤ : Submodule (A4 k) (P1 k)) ≤ LinearMap.ker g := by
      rw [Submodule.pow_one, Submodule.smul_le]
      intro a ha p _
      rw [LinearMap.mem_ker]
      change (a * p.1) • x = 0
      rw [mul_smul]
      exact hjS a ha _
    have : IsSimpleModule (A4 k) (S1 k) := isSimple_S1 k
    exact lift_simple_from_PIM k g hg_ne hker hlayers.1.some
  · by_cases h2 : toAlg k e2Mask • x ≠ 0
    · right
      let g : P2 k →ₗ[A4 k] S := {
        toFun := fun p => p.1 • x
        map_add' := fun p q => add_smul p.1 q.1 x
        map_smul' := fun a p => mul_smul a p.1 x
      }
      have hg_ne : g ≠ 0 := by
        intro h0
        have hval := LinearMap.congr_fun h0 ⟨toAlg k e2Mask, (e_idem_alg k).2.1⟩
        exact h2 (by simpa [g] using hval)
      have hker : (Ring.jacobson (A4 k) ^ 1) • (⊤ : Submodule (A4 k) (P2 k)) ≤ LinearMap.ker g := by
        rw [Submodule.pow_one, Submodule.smul_le]
        intro a ha p _
        rw [LinearMap.mem_ker]
        change (a * p.1) • x = 0
        rw [mul_smul]
        exact hjS a ha _
      have : IsSimpleModule (A4 k) (S2 k) := isSimple_S2 k
      exact lift_simple_from_PIM k g hg_ne hker hlayers.2.2.2.2.2.1.some
    · right
      push Not at h1 h2
      have h3 : toAlg k e3Mask • x ≠ 0 := by
        intro h30
        rw [h1, h2, h30, add_zero, add_zero] at hsum
        exact hx0 hsum.symm
      let g3 : P3 k →ₗ[A4 k] S := {
        toFun := fun p => p.1 • x
        map_add' := fun p q => add_smul p.1 q.1 x
        map_smul' := fun a p => mul_smul a p.1 x
      }
      let g : P2 k →ₗ[A4 k] S := g3.comp (equivP2P3 k).toLinearMap
      have hg_ne : g ≠ 0 := by
        intro h0
        have hval := LinearMap.congr_fun h0 ((equivP2P3 k).symm ⟨toAlg k e3Mask, (e_idem_alg k).2.2.1⟩)
        simpa [g, g3] using h3 (by simpa [g, g3] using hval)
      have hker : (Ring.jacobson (A4 k) ^ 1) • (⊤ : Submodule (A4 k) (P2 k)) ≤ LinearMap.ker g := by
        rw [Submodule.pow_one, Submodule.smul_le]
        intro a ha p _
        rw [LinearMap.mem_ker]
        dsimp only [g, g3, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
          LinearMap.coe_mk, AddHom.coe_mk]
        rw [map_smul]
        change (a * (equivP2P3 k p).1) • x = 0
        rw [mul_smul]
        exact hjS a ha _
      have : IsSimpleModule (A4 k) (S2 k) := isSimple_S2 k
      exact lift_simple_from_PIM k g hg_ne hker hlayers.2.2.2.2.2.1.some

end

end StructureAndLoewy

end OMA.P_mo_379026

open OMA.P_mo_379026 in
theorem OMA.solution : type_of% @OMA.S_mo_379026.main := by
  intro k _ _
  dsimp only
  refine ⟨jacobson_loewy_length k, ?_⟩
  refine ⟨S1 k, S2 k, P1 k, P2 k,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    ?_⟩
  obtain ⟨hl1, hl2, hl3, hl4, hl5, hl6, hl7, hl8, hl9, hl10⟩ := all_layers_P1_P2 k
  refine ⟨isSimple_S1 k, finrank_S1 k,
    isSimple_S2 k, finrank_S2 k,
    simple_classification k,
    proj_P1 k, proj_P2 k,
    indecomp_of_simple_top k (isSimple_S1 k) hl1.some hl5,
    indecomp_of_simple_top k (isSimple_S2 k) hl6.some hl10,
    (finrank_P123 k).1, (finrank_P123 k).2.1,
    non_iso_P1_P2 k,
    ⟨equivDecomp k⟩,
    hl1, hl2, hl3, hl4, hl5,
    hl6, hl7, hl8, hl9, hl10⟩

