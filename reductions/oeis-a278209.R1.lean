import OMAStatements.S_oeis_a278209

-- Credit: @nixhound
namespace OMA.R_oeis_a278209_R1

open OMA.S_oeis_a278209

/-- Prime powers covered by the Ahlgren–Boylan distribution theorem. -/
def H1 : Prop := ∀ q e : ℕ, q.Prime → 5 ≤ q → 0 < e → ∀ r : ℕ,
  ∃ k : ℕ, 1 ≤ k ∧ p k ≡ r [MOD q^e]

/-- The two remaining prime bases after the checked cases modulo 16 and 27. -/
def H2 : Prop := ∀ q e : ℕ, (q = 2 ∧ 4 < e ∨ q = 3 ∧ 3 < e) → ∀ r : ℕ,
  ∃ k : ℕ, 1 ≤ k ∧ p k ≡ r [MOD q^e]

/-- On coprime factors, two already attained partition residues have a common index. -/
def H3 : Prop := ∀ q e m : ℕ, q.Prime → 0 < e → 1 < m → (q^e).Coprime m →
  ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → ∃ k : ℕ, 1 ≤ k ∧
    p k ≡ p i [MOD q^e] ∧ p k ≡ p j [MOD m]

theorem residue_coverage_iff (f : ℕ → ℕ) :
    (∀ n : ℕ, 1 ≤ n → ∀ r : ℕ, ∃ k : ℕ, 1 ≤ k ∧ f k ≡ r [MOD n]) ↔
    (∀ q e : ℕ, q.Prime → 0 < e → ∀ r : ℕ,
      ∃ k : ℕ, 1 ≤ k ∧ f k ≡ r [MOD q^e]) ∧
    (∀ q e m : ℕ, q.Prime → 0 < e → 1 < m → (q^e).Coprime m →
      ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → ∃ k : ℕ, 1 ≤ k ∧
        f k ≡ f i [MOD q^e] ∧ f k ≡ f j [MOD m]) := by
  constructor
  · intro h
    constructor
    · intro q e hq _ r
      exact h (q^e) (Nat.one_le_pow _ _ hq.pos) r
    · intro q e m hq _ hm hcop i j _ _
      let r := Nat.chineseRemainder hcop (f i) (f j)
      obtain ⟨k, hk, hr⟩ := h (q^e*m) (Nat.mul_pos (pow_pos hq.pos _) (by omega)) r
      obtain ⟨hleft,hright⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mpr hr
      exact ⟨k,hk,hleft.trans r.property.1,hright.trans r.property.2⟩
  · rintro ⟨hpow, hglue⟩ n
    induction n using Nat.recOnPrimePow with
    | zero => omega
    | one => exact fun _ _ ↦ ⟨1, by decide, Nat.modEq_one⟩
    | prime_pow_mul m q e hq hnd he ih =>
      intro hn r
      obtain ⟨i, hi, hri⟩ := hpow q e hq he r
      by_cases hm : m = 1
      · simpa [hm] using ⟨i,hi,hri⟩
      have hmz : m ≠ 0 := by rintro rfl; simp at hn
      have hm' : 1 < m := by omega
      have hcop : (q^e).Coprime m := by simpa [he, hq.coprime_iff_not_dvd] using hnd
      obtain ⟨j,hj,hrj⟩ := ih hm'.le r
      obtain ⟨k,hk,hl,hr⟩ := hglue q e m hq he hm' hcop i j hi hj
      exact ⟨k,hk,(Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hl.trans hri,hr.trans hrj⟩⟩



open Nat

set_option maxRecDepth 100000 in
set_option maxHeartbeats 9000000 in
theorem partition_cover_16_27 {m : ℕ} (hm : m = 16 ∨ m = 27) (r : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ Fintype.card (Nat.Partition k) % m = r % m := by
  let Restricted (d n : ℕ) := {p : Nat.Partition n // ∀ i ∈ p.parts, i ≤ d}
  have restricted_step (d t : ℕ) :
      Fintype.card (Restricted (d+1) (t+d+1)) =
        Fintype.card (Restricted d (t+d+1)) + Fintype.card (Restricted (d+1) t) := by
    classical
    let R := Restricted (d+1) (t+d+1)
    let A (p : R) := d+1 ∉ p.val.parts
    let l : {p : R // A p} ≃ Restricted d (t+d+1) := {
      toFun := fun p => ⟨p.val.val, fun i h => by
        have h1 := p.val.property i h
        have h2 := p.property
        change d+1 ∉ p.val.val.parts at h2
        by_contra!
        have : i = d+1 := by omega
        exact h2 (this ▸ h)⟩
      invFun := fun p => ⟨⟨p.val, fun i hi => (p.property i hi).trans (Nat.le_succ d)⟩,
        fun h => by have := p.property (d+1) h; omega⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    let erase (p : R) (h : d+1 ∈ p.val.parts) : Restricted (d+1) t :=
      ⟨⟨p.val.parts.erase (d+1), fun hm => p.val.parts_pos (Multiset.mem_of_mem_erase hm), by
        have hh := congrArg Multiset.sum (Multiset.cons_erase h)
        rw [Multiset.sum_cons, p.val.parts_sum] at hh
        omega⟩, fun i hi => p.property _ (Multiset.mem_of_mem_erase hi)⟩
    let ins (p : Restricted (d+1) t) : R :=
      ⟨⟨(d+1) ::ₘ p.val.parts, fun hi => by
        rcases Multiset.mem_cons.mp hi with rfl | hm
        · omega
        · exact p.val.parts_pos hm, by simp only [Multiset.sum_cons, p.val.parts_sum]; omega⟩,
        fun i hi => by
          rcases Multiset.mem_cons.mp hi with rfl | hm
          · exact le_rfl
          · exact p.property i hm⟩
    let r : {p : R // ¬ A p} ≃ Restricted (d+1) t := {
      toFun := fun p => erase p.val (not_not.mp p.property)
      invFun := fun p => ⟨ins p, fun ha => ha (Multiset.mem_cons_self _ _)⟩
      left_inv := fun p => by
        apply Subtype.ext
        apply Subtype.ext
        apply Nat.Partition.ext
        exact Multiset.cons_erase (not_not.mp p.property)
      right_inv := fun p => by
        apply Subtype.ext
        apply Nat.Partition.ext
        exact Multiset.erase_cons_head _ _ }
    exact (Fintype.card_congr ((Equiv.sumCompl A).symm.trans (Equiv.sumCongr l r))).trans
      Fintype.card_sum


  have restricted_full {n d : ℕ} (h : n ≤ d) :
      Fintype.card (Restricted d n) = Fintype.card (Nat.Partition n) :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ _ hi => (Nat.Partition.le_of_mem_parts hi).trans h)

  have restricted_base (n : ℕ) :
      Fintype.card (Restricted 0 n) = if n = 0 then 1 else 0 := by
    cases n with
    | zero => simp [restricted_full]
    | succ n =>
      simp only [Nat.succ_ne_zero, if_false]
      apply Fintype.card_eq_zero_iff.mpr
      refine ⟨fun p => ?_⟩
      have hh : p.val.parts = 0 := Multiset.eq_zero_of_forall_notMem fun i hi =>
        (Nat.not_lt_of_ge (p.property i hi)) (p.val.parts_pos hi)
      have hz := p.val.parts_sum
      simp [hh] at hz

  let rowPrefix (old : Array ℕ) (d : ℕ) (n : ℕ) : Array ℕ := Nat.rec #[]
    (fun j a => a.push (old[j]?.getD 0 + if d ≤ j then a[j-d]?.getD 0 else 0)) n
  have row_succ (old : Array ℕ) (d n : ℕ) :
      rowPrefix old d (n+1) = (rowPrefix old d n).push (old[n]?.getD 0 +
        if d ≤ n then (rowPrefix old d n)[n-d]?.getD 0 else 0) := rfl
  let table (N d : ℕ) : Array ℕ :=
    Nat.rec (Array.ofFn fun j : Fin (N+1) => if j.val = 0 then 1 else 0)
      (fun p old => rowPrefix old (p+1) (N+1)) d
  have table_zero (N : ℕ) :
      table N 0 = Array.ofFn (fun j : Fin (N+1) => if j.val = 0 then 1 else 0) := rfl
  have table_succ (N d : ℕ) :
      table N (d+1) = rowPrefix (table N d) (d+1) (N+1) := rfl
  have rowPrefix_size (old : Array ℕ) (d n : ℕ) : (rowPrefix old d n).size = n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [row_succ,ih]

  have rowPrefix_correct (N d : ℕ) (old : Array ℕ)
      (hold : ∀ j ≤ N, old[j]?.getD 0 = Fintype.card (Restricted d j)) :
      ∀ n ≤ N+1, ∀ j < n, (rowPrefix old (d+1) n)[j]?.getD 0 = Fintype.card (Restricted (d+1) j) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hN j hj
      by_cases h : j < n
      · rw [row_succ, Array.getElem?_push_lt (by simpa only [rowPrefix_size] using h)]
        have hh := ih (by omega) j h
        rw [getElem?_pos _ _ (by simpa only [rowPrefix_size] using h)] at hh
        exact hh
      · have heq : j = n := by omega
        subst j
        rw [row_succ]
        have last (v : ℕ) : ((rowPrefix old (d+1) n).push v)[n]? = some v := by
          simpa only [rowPrefix_size] using (Array.getElem?_push_size (xs := rowPrefix old (d+1) n) (x := v))
        rw [last, Option.getD_some, hold n (by omega)]
        by_cases h : d+1 ≤ n
        · rw [if_pos h, ih (by omega) (n-(d+1)) (by omega)]
          have hh := restricted_step d (n-(d+1))
          rw [show n-(d+1)+d+1 = n by omega] at hh
          exact hh.symm
        · rw [if_neg h, add_zero, restricted_full (by omega), restricted_full (by omega)]

  have table_correct (N d j : ℕ) (hj : j ≤ N) :
      (table N d)[j]?.getD 0 = Fintype.card (Restricted d j) := by
    induction d generalizing j with
    | zero =>
      rw [restricted_base, table_zero, getElem?_pos]
      · simp
      · simp; omega
    | succ d ih =>
      rw [table_succ]
      exact rowPrefix_correct N d (table N d) ih (N+1) le_rfl j (by omega)

  have part_lookup (N j : ℕ) (hj : j ≤ N) :
      Fintype.card (Nat.Partition j) = (table N N)[j]?.getD 0 :=
    (restricted_full hj).symm.trans (table_correct N N j hj).symm
  let values : Array ℕ := #[1,1,2,3,5,7,11,15,22,30,42,56,77,101,135,176,231,297,385,490,627,792,1002,1255,1575,1958,2436,3010,3718,4565,5604,6842,8349,10143,12310,14883,17977,21637,26015,31185,37338,44583,53174,63261,75175,89134,105558,124754,147273,173525,204226,239943,281589,329931,386155,451276,526823,614154,715220,831820,966467,1121505,1300156,1505499,1741630,2012558,2323520,2679689,3087735,3554345,4087968,4697205,5392783,6185689]
  have ht : table 73 73 = values := by decide
  have hl (q : ℕ) (hq : q=16 ∨ q=27) : ∀ b : Fin q, ∃ t : Fin 73,
      values[t.val+1]?.getD 0 % q = b.val := by
    rcases hq with rfl | rfl <;> decide
  obtain ⟨t, h⟩ := hl m hm ⟨r%m, Nat.mod_lt _ (by omega)⟩
  refine ⟨t.val+1, by omega, ?_⟩
  rw [part_lookup 73 _ (by omega), ht]
  exact h

theorem factor_small (f : ℕ → ℕ)
    (cert : ∀ M : ℕ, (M=16 ∨ M=27) → ∀ r : ℕ, ∃ k ≥ 1, f k % M = r % M)
    (hsmall : ∀ q e : ℕ, (q=2 ∧ 4<e ∨ q=3 ∧ 3<e) → ∀ r : ℕ,
        ∃ k ≥ 1, f k ≡ r [MOD q^e])
    {q e : ℕ} (hq : q=2 ∨ q=3) (r : ℕ) : ∃ k ≥ 1, f k ≡ r [MOD q^e] := by
  have descend {m M : ℕ} (hd : m ∣ M) (hM : M=16 ∨ M=27) : ∃ k ≥ 1, f k ≡ r [MOD m] := by
    obtain ⟨k,hk,h⟩ := cert M hM r
    exact ⟨k,hk,(show f k ≡ r [MOD M] from h).of_dvd hd⟩
  rcases hq with rfl | rfl
  · by_cases he : e ≤ 4
    · exact descend (M := 2^4) (pow_dvd_pow 2 he) (Or.inl rfl)
    · exact hsmall _ _ (Or.inl ⟨rfl,by omega⟩) r
  · by_cases he : e ≤ 3
    · exact descend (M := 3^3) (pow_dvd_pow 3 he) (Or.inr rfl)
    · exact hsmall _ _ (Or.inr ⟨rfl,by omega⟩) r


theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a278209.main := by
  intro hlarge hsmall hjoin
  apply (residue_coverage_iff p).mpr
  refine ⟨?_,hjoin⟩
  intro q e hq he r
  by_cases h : 5 ≤ q
  · exact hlarge q e hq h he r
  have cases : q = 2 ∨ q = 3 := by
    have hl := hq.two_le
    interval_cases q <;> norm_num at *
  exact factor_small p (fun _ hm r => partition_cover_16_27 hm r) hsmall cases r

end OMA.R_oeis_a278209_R1
