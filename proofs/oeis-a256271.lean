import OMAStatements.S_oeis_a256271

/-!
A squarefree sieve supplies arbitrarily many common neighbors below each sufficiently
large current term. If the walk omits an integer, those common neighbors force a
strictly decreasing tail of least admissible successors.
-/

namespace A256271

def Adj (x y : ℕ) : Prop := Squarefree (x ^ 2 + y ^ 2)

private instance (x y : ℕ) : Decidable (Adj x y) :=
  inferInstanceAs (Decidable (Squarefree (x ^ 2 + y ^ 2)))

/-- The exact common-neighbor estimate needed by the greedy walk. -/
def q6 : Prop :=
  ∀ b k : ℕ, 0 < b → ∃ N : ℕ, ∀ x ≥ N,
    ∃ y : ℕ, k < y ∧ y < x ∧ Adj x y ∧ Adj b y

private theorem q30 (h : q6) (b : ℕ+) (seen : Finset ℕ) :
    ∃ y : ℕ, 0 < y ∧ y ∉ seen ∧ Adj b y := by
  obtain ⟨N, hN⟩ := h b (seen.sup id) b.prop
  obtain ⟨y, hy, _, _, hadj⟩ := hN N le_rfl
  refine ⟨y, lt_of_le_of_lt (Nat.zero_le _) hy, ?_, hadj⟩
  exact fun hmem => (not_lt_of_ge (Finset.le_sup (f := id) hmem)) hy

private noncomputable def q79 (h : q6) (b : ℕ+) (seen : Finset ℕ) : ℕ+ :=
  ⟨Nat.find (q30 h b seen), (Nat.find_spec (q30 h b seen)).1⟩

private noncomputable def q49 (h : q6) : ℕ → ℕ+ × Finset ℕ
  | 0 => (1, {1})
  | n + 1 =>
      let previous := q49 h n
      let current := q79 h previous.1 previous.2
      (current, insert (current : ℕ) previous.2)

private noncomputable def term (h : q6) (n : ℕ) : ℕ+ := (q49 h n).1

private theorem q63 (h : q6) (n v : ℕ) :
    v ∈ (q49 h n).2 ↔ ∃ i ≤ n, (term h i : ℕ) = v := by
  induction n with
  | zero => simp [q49, term, eq_comm]
  | succ n ih =>
      change v ∈ insert (term h (n + 1) : ℕ) (q49 h n).2 ↔ _
      rw [Finset.mem_insert, ih]
      constructor
      · rintro (he | ⟨i, hi, hei⟩)
        · exact ⟨n + 1, le_rfl, he.symm⟩
        · exact ⟨i, hi.trans (Nat.le_succ n), hei⟩
      · rintro ⟨i, hi, he⟩
        by_cases hin : i ≤ n
        · exact Or.inr ⟨i, hin, he⟩
        · have : i = n + 1 := by omega
          exact Or.inl (this ▸ he).symm

private theorem q72 (h : q6) (n : ℕ) :
    (term h (n + 1) : ℕ) ∉ (q49 h n).2 ∧ Adj (term h n) (term h (n + 1)) := by
  exact (Nat.find_spec (q30 h (term h n) (q49 h n).2)).2

private theorem q71 (h : q6) (n y : ℕ) (hy : 0 < y)
    (hfresh : y ∉ (q49 h n).2) (hadj : Adj (term h n) y) :
    (term h (n + 1) : ℕ) ≤ y :=
  Nat.find_min' (q30 h (term h n) (q49 h n).2) ⟨hy, hfresh, hadj⟩

private theorem q52 (h : q6) : Function.Injective (term h) := by
  have different : ∀ ⦃i j⦄, i < j → term h i ≠ term h j := by
    intro i j hij he
    cases j with
    | zero => omega
    | succ j =>
      apply (q72 h j).1
      exact (q63 h j _).2 ⟨i, Nat.le_of_lt_succ hij, congrArg Subtype.val he⟩
  intro i j he
  exact le_antisymm (le_of_not_gt fun hi => different hi he.symm)
    (le_of_not_gt fun hj => different hj he)

private theorem q69 (h : q6) : Function.Surjective (term h) := by
  intro b
  by_contra hb
  let a (n : ℕ) := (term h n : ℕ)
  have ha : Function.Injective a := Subtype.val_injective.comp (q52 h)
  have missed (n : ℕ) : term h n ≠ b := fun he => hb ⟨n, he⟩
  have small (n : ℕ) (hadj : Adj (a n) b) : a (n + 1) < b := by
    have hfresh : (b : ℕ) ∉ (q49 h n).2 := by
      intro hm
      obtain ⟨i, _, hi⟩ := (q63 h n b).1 hm
      exact missed i (Subtype.ext hi)
    exact lt_of_le_of_ne (q71 h n b b.prop hfresh hadj)
      (fun he => missed (n + 1) (Subtype.ext he))
  have hfinite : {n : ℕ | Adj (a n) b}.Finite := by
    have hi : Function.Injective (fun n : ℕ => a (n + 1)) :=
      ha.comp (fun _ _ hEq => Nat.succ.inj hEq)
    exact ((Set.finite_Iio (b : ℕ)).preimage hi.injOn).subset fun n hn => small n hn
  obtain ⟨K, hK⟩ := (hfinite.image a).bddAbove
  obtain ⟨X, hX⟩ := h b K b.prop
  obtain ⟨N, hN⟩ := ((Set.finite_Iio X).preimage ha.injOn).bddAbove
  have descent (n : ℕ) (hn : N < n) : a (n + 1) < a n := by
    have hnX : X ≤ a n := by
      apply le_of_not_gt
      intro hx
      exact (not_le_of_gt hn) (hN hx)
    obtain ⟨y, hyK, hyx, hxy, hyb⟩ := hX (a n) hnX
    have hfresh : y ∉ (q49 h n).2 := by
      intro hm
      obtain ⟨i, _, hi⟩ := (q63 h n y).1 hm
      apply (not_le_of_gt hyK)
      refine hK ⟨i, ?_, hi⟩
      change Adj (a i) b
      change a i = y at hi
      rw [hi]
      simpa [Adj, add_comm] using hyb
    exact (q71 h n y (lt_of_le_of_lt (Nat.zero_le _) hyK) hfresh hxy).trans_lt hyx
  have bound (k : ℕ) : a (N + 1 + k) + k ≤ a (N + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
        have hl : a (N + 1 + (k + 1)) < a (N + 1 + k) := by
          simpa only [← Nat.add_assoc] using descent (N + 1 + k) (by omega)
        calc
          a (N + 1 + (k + 1)) + (k + 1) ≤ a (N + 1 + k) + k := by omega
          _ ≤ a (N + 1) := ih
  have contradiction := bound (a (N + 1) + 1)
  omega

/-- The uniform squarefree common-neighbor estimate implies the exact OEIS claim. -/
theorem permutation_of_common_neighbors (h : q6) :
    ∃ a : ℕ+ → ℕ+,
      a 1 = 1 ∧
      (∀ n : ℕ+, IsLeast
        {k : ℕ+ | (∀ i : ℕ+, i ≤ n → a i ≠ k) ∧
          Squarefree ((k : ℕ) ^ 2 + (a n : ℕ) ^ 2)}
        (a (n + 1))) ∧
      Function.Bijective a := by
  let a (n : ℕ+) := term h n.natPred
  refine ⟨a, rfl, ?_, ?_⟩
  · intro n
    have hn : (n + 1).natPred = n.natPred + 1 := by
      have h₁ := PNat.natPred_add_one n
      have h₂ := PNat.natPred_add_one (n + 1)
      rw [PNat.add_coe] at h₂
      change (n + 1).natPred + 1 = (n : ℕ) + 1 at h₂
      omega
    have hcompare (y : ℕ+) :
        (∀ i : ℕ+, i ≤ n → a i ≠ y) ↔ (y : ℕ) ∉ (q49 h n.natPred).2 := by
      rw [q63]
      constructor
      · intro hfresh
        rintro ⟨i, hi, he⟩
        have hpred : i.succPNat.natPred = i := by simp [PNat.natPred, Nat.succPNat]
        apply hfresh i.succPNat (PNat.natPred_le_natPred.mp (hpred ▸ hi))
        apply Subtype.ext
        change (term h i.succPNat.natPred : ℕ) = y
        simpa only [hpred] using he
      · intro hfresh i hi he
        exact hfresh ⟨i.natPred, PNat.natPred_monotone hi, congrArg Subtype.val he⟩
    refine ⟨?_, ?_⟩
    · have step := q72 h n.natPred
      exact ⟨(hcompare _).2 (by simpa [a, hn] using step.1),
        by simpa [a, hn, Adj, add_comm] using step.2⟩
    · intro y hy
      have hle := q71 h n.natPred y y.prop ((hcompare y).1 hy.1)
        (by simpa [Adj, a, add_comm] using hy.2)
      change (a (n + 1) : ℕ) ≤ (y : ℕ)
      simpa [a, hn] using hle
  · refine ⟨(q52 h).comp PNat.natPred_injective, ?_⟩
    intro b
    obtain ⟨n, he⟩ := q69 h b
    exact ⟨n.succPNat, by simpa [a, PNat.natPred, Nat.succPNat] using he⟩

end A256271

namespace A256271

open scoped BigOperators

/-- If the prime divides the fixed summand, the bad values form the zero class modulo p. -/
theorem q7 {p d y : ℕ} (hp : p.Prime) (hd : p ∣ d) :
    p ^ 2 ∣ y ^ 2 + d ^ 2 ↔ p ∣ y := by
  constructor
  · intro h
    have hsum : p ∣ y ^ 2 + d ^ 2 :=
      (dvd_pow_self p (by decide : 2 ≠ 0)).trans h
    have hd₂ : p ∣ d ^ 2 := hd.trans (dvd_pow_self d (by decide : 2 ≠ 0))
    exact hp.dvd_of_dvd_pow ((Nat.dvd_add_iff_left hd₂).2 hsum)
  · intro hy
    exact dvd_add (pow_dvd_pow_of_dvd hy 2) (pow_dvd_pow_of_dvd hd 2)

/-- Any two roots in the unit case are equal up to sign modulo the prime square. -/
theorem q21 {p d x y : ℕ} (hp : p.Prime)
    (hp₂ : 2 < p) (hd : ¬ p ∣ d) (hx : p ^ 2 ∣ x ^ 2 + d ^ 2)
    (hy : p ^ 2 ∣ y ^ 2 + d ^ 2) :
    (p : ℤ) ^ 2 ∣ (x : ℤ) - y ∨ (p : ℤ) ^ 2 ∣ (x : ℤ) + y := by
  have hpI : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hnx : ¬ p ∣ x := fun h => hd ((q7 hp h).1
    (by simpa [add_comm] using hx))
  have hxI : (p : ℤ) ^ 2 ∣ (x : ℤ) ^ 2 + (d : ℤ) ^ 2 := by exact_mod_cast hx
  have hyI : (p : ℤ) ^ 2 ∣ (y : ℤ) ^ 2 + (d : ℤ) ^ 2 := by exact_mod_cast hy
  have hprod : (p : ℤ) ^ 2 ∣ ((x : ℤ) - y) * ((x : ℤ) + y) := by
    rw [show ((x : ℤ) - y) * ((x : ℤ) + y) =
      ((x : ℤ) ^ 2 + (d : ℤ) ^ 2) - ((y : ℤ) ^ 2 + (d : ℤ) ^ 2) by ring]
    exact dvd_sub hxI hyI
  by_cases hminus : (p : ℤ) ∣ (x : ℤ) - y
  · have hplus : ¬ (p : ℤ) ∣ (x : ℤ) + y := by
      intro hs
      have htwo : (p : ℤ) ∣ 2 * (x : ℤ) := by
        rw [show 2 * (x : ℤ) = ((x : ℤ) - y) + ((x : ℤ) + y) by ring]
        exact dvd_add hminus hs
      have htwo' : p ∣ 2 * x := by exact_mod_cast htwo
      rcases hp.dvd_mul.mp htwo' with hpD | hxD
      · exact (not_le_of_gt hp₂) (Nat.le_of_dvd (by decide : 0 < 2) hpD)
      · exact hnx hxD
    exact Or.inl (hpI.pow_dvd_of_dvd_mul_right 2 hplus hprod)
  · exact Or.inr (hpI.pow_dvd_of_dvd_mul_left 2 hminus hprod)

/-- A single residue class modulo m has at most floor(n/m)+1 elements in [0,n). -/
theorem q35 (m n r : ℕ) :
    ((Finset.range n).filter (fun x => x % m = r)).card ≤ n / m + 1 := by
  rw [← Finset.card_range (n / m + 1)]
  refine Finset.card_le_card_of_injOn (fun x => x / m) ?_ ?_
  · intro x hx
    have hxn := (Finset.mem_filter.mp hx).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (Nat.le_of_lt (Finset.mem_range.mp hxn))))
  · intro x hx y hy hdiv
    change x / m = y / m at hdiv
    have hrx := (Finset.mem_filter.mp hx).2
    have hry := (Finset.mem_filter.mp hy).2
    calc
      x = x % m + m * (x / m) := (Nat.mod_add_div x m).symm
      _ = y % m + m * (y / m) := by rw [hrx, hry, hdiv]
      _ = y := Nat.mod_add_div y m

/-- Coprime classes can be counted modulo the product of their moduli. -/
theorem q41 {m p : ℕ} (h : m.Coprime p) (n r s : ℕ) :
    ((Finset.range n).filter (fun x => x ≡ r [MOD m] ∧ x ≡ s [MOD p])).card
      ≤ n / (m * p) + 1 := by
  let v := Nat.chineseRemainder h r s
  have hf : (Finset.range n).filter (fun x => x ≡ r [MOD m] ∧ x ≡ s [MOD p]) =
      (Finset.range n).filter (fun x => x % (m * p) = (v : ℕ) % (m * p)) := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hxN, hx, hy⟩
      exact ⟨hxN, Nat.chineseRemainder_modEq_unique h hx hy⟩
    · rintro ⟨hxN, hx⟩
      change x ≡ (v : ℕ) [MOD m * p] at hx
      have hx' := (Nat.modEq_and_modEq_iff_modEq_mul h).2 hx
      exact ⟨hxN, hx'.1.trans v.prop.1, hx'.2.trans v.prop.2⟩
  rw [hf]
  exact q35 _ _ _

/-- Every full block of length m contributes all allowed residue classes. -/
theorem q42 {m : ℕ} (hm : 0 < m) (n : ℕ) (residues : Finset ℕ)
    (hres : ∀ r ∈ residues, r < m) :
    n / m * residues.card ≤
      ((Finset.range n).filter (fun x => x % m ∈ residues)).card := by
  rw [← Finset.card_range (n / m), ← Finset.card_product]
  let f (pair : ℕ × ℕ) := pair.2 + m * pair.1
  have recovered (q r : ℕ) (hr : r < m) :
      f (q, r) / m = q ∧ f (q, r) % m = r := by
    simp [f, Nat.add_mul_div_left r q hm, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · rintro ⟨q, r⟩ hqr
    obtain ⟨hq, hr⟩ := Finset.mem_product.mp hqr
    have hq' := Nat.succ_le_of_lt (Finset.mem_range.mp hq)
    have hblock := (Nat.mul_le_mul_left m hq').trans
      (by simpa [Nat.mul_comm] using Nat.div_mul_le_self n m)
    have hlt := hres r hr
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
    · calc
        f (q, r) < m * (q + 1) := by
          simp only [f, Nat.mul_add, Nat.mul_one]
          omega
        _ ≤ n := hblock
    · exact (recovered q r hlt).2.symm ▸ hr
  · rintro ⟨q, r⟩ hqr ⟨q', r'⟩ hqr' he
    have hr := hres r (Finset.mem_product.mp hqr).2
    have hr' := hres r' (Finset.mem_product.mp hqr').2
    exact Prod.ext
      ((recovered q r hr).1.symm.trans ((congrArg (· / m) he).trans (recovered q' r' hr').1))
      ((recovered q r hr).2.symm.trans ((congrArg (· % m) he).trans (recovered q' r' hr').2))

/-- A further coprime congruence cuts each allowed residue class separately. -/
theorem q13 {m p : ℕ} (h : m.Coprime p)
    (n s : ℕ) (residues : Finset ℕ) :
    ((Finset.range n).filter (fun x => x % m ∈ residues ∧ x ≡ s [MOD p])).card
      ≤ residues.card * (n / (m * p) + 1) := by
  classical
  let inClass (r : ℕ) :=
    (Finset.range n).filter (fun x => x ≡ r [MOD m] ∧ x ≡ s [MOD p])
  have hsub : (Finset.range n).filter (fun x => x % m ∈ residues ∧ x ≡ s [MOD p]) ⊆
      residues.biUnion inClass := by
    intro x hx
    obtain ⟨hxN, hxR, hxS⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_biUnion.mpr ⟨x % m, hxR, Finset.mem_filter.mpr ⟨hxN, ?_, hxS⟩⟩
    exact (Nat.mod_mod x m).symm
  exact (Finset.card_le_card hsub).trans
    (Finset.card_biUnion_le_card_mul residues inClass _ (fun r _ =>
      q41 h n r s))

/-- Coprime moduli multiply the number of independent allowed residue classes. -/
theorem q26 {m p : ℕ} (hm : 0 < m) (hp : 0 < p)
    (h : m.Coprime p) (r s : Finset ℕ)
    (hr : ∀ x ∈ r, x < m) (hs : ∀ y ∈ s, y < p) :
    ((Finset.range (m * p)).filter (fun x => x % m ∈ r ∧ x % p ∈ s)).card
      = r.card * s.card := by
  rw [← Finset.card_product]
  refine Finset.card_nbij (fun x => (x % m, x % p)) ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_product.mpr (Finset.mem_filter.mp hx).2
  · intro x hx y hy he
    have hmxy : x ≡ y [MOD m] := congrArg Prod.fst he
    have hpxy : x ≡ y [MOD p] := congrArg Prod.snd he
    exact ((Nat.modEq_and_modEq_iff_modEq_mul h).1 ⟨hmxy, hpxy⟩).eq_of_lt_of_lt
      (Finset.mem_range.mp (Finset.mem_filter.mp hx).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hy).1)
  · rintro ⟨x, y⟩ hxy
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    let z := Nat.chineseRemainder h x y
    have hxmod : (z : ℕ) % m = x % m := z.prop.1
    have hymod : (z : ℕ) % p = y % p := z.prop.2
    have hzx : (z : ℕ) % m = x := hxmod.trans (Nat.mod_eq_of_lt (hr x hx))
    have hzy : (z : ℕ) % p = y := hymod.trans (Nat.mod_eq_of_lt (hs y hy))
    refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩, Prod.ext hzx hzy⟩
    · exact Nat.chineseRemainder_lt_mul h x y hm.ne' hp.ne'
    · rw [hzx, hzy]
      exact ⟨hx, hy⟩

def q0 (s : Finset ℕ) : ℕ := ∏ p ∈ s, p ^ 2

private lemma q34 (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime) :
    0 < q0 s :=
  Finset.prod_pos fun p hp => pow_pos (h p hp).pos 2

noncomputable def q2 (s : Finset ℕ) (a b : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (q0 s)).filter fun r => ∀ p ∈ s,
    (¬ p ^ 2 ∣ r ^ 2 + a ^ 2) ∧ (¬ p ^ 2 ∣ r ^ 2 + b ^ 2)

theorem q10 {s : Finset ℕ} {a b r : ℕ} :
    r ∈ q2 s a b ↔ r < q0 s ∧
      ∀ p ∈ s, (¬ p ^ 2 ∣ r ^ 2 + a ^ 2) ∧ (¬ p ^ 2 ∣ r ^ 2 + b ^ 2) := by
  classical
  simp only [q2, Finset.mem_filter, Finset.mem_range]

private lemma q9 {p m a r : ℕ} (h : p ^ 2 ∣ m) :
    p ^ 2 ∣ (r % m) ^ 2 + a ^ 2 ↔ p ^ 2 ∣ r ^ 2 + a ^ 2 := by
  have hr := (((Nat.mod_modEq r m).of_dvd h).pow 2).add (Nat.ModEq.refl (a ^ 2))
  rw [← Nat.modEq_zero_iff_dvd, ← Nat.modEq_zero_iff_dvd]
  exact ⟨hr.symm.trans, hr.trans⟩

theorem q18 (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime) (a b r : ℕ) :
    r % q0 s ∈ q2 s a b ↔
      ∀ p ∈ s, (¬ p ^ 2 ∣ r ^ 2 + a ^ 2) ∧ (¬ p ^ 2 ∣ r ^ 2 + b ^ 2) := by
  rw [q10, and_iff_right (Nat.mod_lt _ (q34 s h))]
  constructor <;> intro hg p hp
  · have hd : p ^ 2 ∣ q0 s := Finset.dvd_prod_of_mem (fun q : ℕ => q ^ 2) hp
    simpa only [q9 (a := a) (r := r) hd,
      q9 (a := b) (r := r) hd] using hg p hp
  · have hd : p ^ 2 ∣ q0 s := Finset.dvd_prod_of_mem (fun q : ℕ => q ^ 2) hp
    simpa only [q9 (a := a) (r := r) hd,
      q9 (a := b) (r := r) hd] using hg p hp

/-- Chinese remaindering makes the cardinality of the sieve a product. -/
theorem q66 (s : Finset ℕ) (h : ∀ p ∈ s, p.Prime) (a b : ℕ) :
    (q2 s a b).card = ∏ p ∈ s, (q2 {p} a b).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [q2, q0]
  | insert p s hp ih =>
      have hpP := h p (Finset.mem_insert_self _ _)
      have hsP (q : ℕ) (hq : q ∈ s) := h q (Finset.mem_insert_of_mem hq)
      have hs₁ : 0 < q0 s := q34 s hsP
      have hp₁ : 0 < p ^ 2 := pow_pos hpP.pos 2
      have hcop : (p ^ 2).Coprime (q0 s) := by
        apply Nat.coprime_prod_right_iff.mpr
        intro q hq
        exact Nat.coprime_pow_primes 2 2 hpP (hsP q hq) (fun he => hp (he ▸ hq))
      have hmem₁ (r : ℕ) : r % (p ^ 2) ∈ q2 {p} a b ↔
          (¬ p ^ 2 ∣ r ^ 2 + a ^ 2) ∧ (¬ p ^ 2 ∣ r ^ 2 + b ^ 2) := by
        simpa [q0] using q18 {p}
          (by simpa using hpP) a b r
      have hSet : q2 (insert p s) a b =
          (Finset.range (p ^ 2 * q0 s)).filter
            (fun r => r % (p ^ 2) ∈ q2 {p} a b ∧
              r % q0 s ∈ q2 s a b) := by
        ext r
        rw [q10, Finset.mem_filter, Finset.mem_range, hmem₁,
          q18 s hsP]
        simp [q0, hp]
      rw [hSet, Finset.prod_insert hp, ← ih hsP]
      exact q26 hp₁ hs₁ hcop _ _
        (fun r hr => by simpa [q0] using (q10.mp hr).1)
        (fun r hr => (q10.mp hr).1)

/-- Residues modulo p² whose square sum with a fixed square is divisible by p². -/
def q4 (p a : ℕ) : Finset ℕ :=
  (Finset.range (p ^ 2)).filter (fun r => p ^ 2 ∣ r ^ 2 + a ^ 2)

theorem q27 {p a r : ℕ} (hp : 0 < p) :
    r % (p ^ 2) ∈ q4 p a ↔ p ^ 2 ∣ r ^ 2 + a ^ 2 := by
  simp only [q4, Finset.mem_filter, Finset.mem_range,
    Nat.mod_lt _ (pow_pos hp 2), true_and, q9 (dvd_refl (p ^ 2))]

theorem q14 {p a : ℕ} (hp : p.Prime) (hp₂ : 2 < p)
    (ha : ¬ p ∣ a) : (q4 p a).card ≤ 2 := by
  classical
  by_cases hne : (q4 p a).Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hxRange := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    have hdX := (Finset.mem_filter.mp hx).2
    have hsub : q4 p a ⊆ {x, p ^ 2 - x} := by
      intro y hy
      have hyRange := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
      have hdY := (Finset.mem_filter.mp hy).2
      rcases q21 hp hp₂ ha hdX hdY with hd | hd
      · have hEq : y ≡ x [MOD p ^ 2] := Nat.modEq_iff_dvd.mpr (by exact_mod_cast hd)
        simp [hEq.eq_of_lt_of_lt hyRange hxRange]
      · have hd' : p ^ 2 ∣ x + y := by exact_mod_cast hd
        have hx₀ : x ≠ 0 := by
          intro h0
          apply ha
          exact (q7 hp (show p ∣ x from h0 ▸ dvd_zero p)).1
            (by simpa [add_comm] using hdX)
        have hxy₀ : 0 < x + y := by omega
        obtain ⟨k, hk⟩ := hd'
        have hk₁ : k = 1 := by
          have hkpos : 0 < k := by
            by_contra! hk₀
            have : k = 0 := by omega
            simp [this] at hk
            omega
          have hkle : k < 2 := by
            by_contra! hh
            have hg := Nat.mul_le_mul_left (p ^ 2) hh
            omega
          omega
        have : y = p ^ 2 - x := by simp [hk₁] at hk; omega
        simp [this]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

private theorem q65 (p : ℕ) (hp : 0 < p) :
    ((Finset.range (p ^ 2)).filter (fun r => p ∣ r)).card ≤ p := by
  refine le_trans ?_ (Finset.card_range p).le
  refine Finset.card_le_card_of_injOn (fun x => x / p) ?_ ?_
  · intro x hx
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hp).2
      (by simpa [pow_two] using Finset.mem_range.mp (Finset.mem_filter.mp hx).1))
  · intro x hx y hy he
    change x / p = y / p at he
    calc
      x = x % p + p * (x / p) := (Nat.mod_add_div x p).symm
      _ = y % p + p * (y / p) := by rw [Nat.mod_eq_zero_of_dvd (Finset.mem_filter.mp hx).2,
        Nat.mod_eq_zero_of_dvd (Finset.mem_filter.mp hy).2, he]
      _ = y := Nat.mod_add_div y p

/-- At most p+4 residues are forbidden at each odd prime. -/
theorem q39 {p : ℕ} (hp : p.Prime) (hp₂ : 2 < p) (a b : ℕ) :
    p ^ 2 ≤ (q2 {p} a b).card + p + 4 := by
  classical
  let multiples := (Finset.range (p ^ 2)).filter (fun r => p ∣ r)
  let extra (d : ℕ) := if p ∣ d then ∅ else q4 p d
  have hExtra (d : ℕ) : (extra d).card ≤ 2 := by
    by_cases hd : p ∣ d
    · simp [extra, hd]
    · simpa [extra, hd] using q14 hp hp₂ hd
  have hbad (d : ℕ) : q4 p d ⊆ multiples ∪ extra d := by
    intro r hr
    by_cases hd : p ∣ d
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hr).1, (q7 hp hd).1
          (Finset.mem_filter.mp hr).2⟩)
    · exact Finset.mem_union_right _ (by simpa [extra, hd] using hr)
  have hsub : q4 p a ∪ q4 p b ⊆ multiples ∪ extra a ∪ extra b := by
    intro r hr
    rcases Finset.mem_union.mp hr with h | h
    · exact Finset.mem_union_left _ (hbad a h)
    · rcases Finset.mem_union.mp (hbad b h) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
      · exact Finset.mem_union_right _ h
  have hbound : (q4 p a ∪ q4 p b).card ≤ p + 4 := by
    have hs := Finset.card_le_card hsub
    have hc₁ := Finset.card_union_le (multiples ∪ extra a) (extra b)
    have hc₂ := Finset.card_union_le multiples (extra a)
    have hm : multiples.card ≤ p := q65 p hp.pos
    have ha := hExtra a
    have hb := hExtra b
    omega
  have he : (q2 {p} a b).card + (q4 p a ∪ q4 p b).card =
      p ^ 2 := by
    have hgood : q2 {p} a b =
        (Finset.range (p ^ 2)).filter (fun r => ¬ (p ^ 2 ∣ r ^ 2 + a ^ 2 ∨
          p ^ 2 ∣ r ^ 2 + b ^ 2)) := by
      ext r
      simp [q10, q0, not_or]
    have hBad : q4 p a ∪ q4 p b =
        (Finset.range (p ^ 2)).filter (fun r => p ^ 2 ∣ r ^ 2 + a ^ 2 ∨
          p ^ 2 ∣ r ^ 2 + b ^ 2) := by
      ext r
      simp only [q4, Finset.mem_union, Finset.mem_filter]
      tauto
    rw [hgood, hBad, Nat.add_comm, Finset.card_filter_add_card_filter_not, Finset.card_range]
  omega

private theorem q70 (d : ℕ) : d ^ 2 % 4 = 0 ∨ d ^ 2 % 4 = 1 := by
  have he : d ^ 2 % 4 = (d % 4) ^ 2 % 4 := ((Nat.mod_modEq d 4).pow 2).symm
  rw [he]
  have hd : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
  rcases hd with hd | hd | hd | hd <;> simp [hd]

/-- The two odd classes are always allowed at the prime two. -/
theorem q38 (a b : ℕ) : 2 ≤ (q2 {2} a b).card := by
  have hodd (r : ℕ) (hr : r = 1 ∨ r = 3) (d : ℕ) :
      ¬ (2 : ℕ) ^ 2 ∣ r ^ 2 + d ^ 2 := by
    change ¬ 4 ∣ r ^ 2 + d ^ 2
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
    rcases hr with rfl | rfl <;> rcases q70 d with hd | hd <;> simp [hd]
  have hs : ({1, 3} : Finset ℕ) ⊆ q2 {2} a b := by
    intro r hr
    have hr' : r = 1 ∨ r = 3 := by simpa using hr
    rw [q10]
    refine ⟨?_, fun p hp => ?_⟩
    · simp only [q0, Finset.prod_singleton]
      rcases hr' with rfl | rfl <;> decide
    · have hp' : p = 2 := by simpa using hp
      subst p
      exact ⟨hodd r hr' a, hodd r hr' b⟩
  exact le_trans (show 2 ≤ ({1, 3} : Finset ℕ).card by decide) (Finset.card_le_card hs)

/-- An additional prime dividing the fixed summand excludes just one class modulo p. -/
theorem q23 {m p a : ℕ} (hp : p.Prime) (ha : p ∣ a)
    (h : m.Coprime p) (n : ℕ) (residues : Finset ℕ) :
    ((Finset.range n).filter (fun x => x % m ∈ residues ∧ p ^ 2 ∣ x ^ 2 + a ^ 2)).card
      ≤ residues.card * (n / (m * p) + 1) := by
  simp only [q7 hp ha, ← Nat.modEq_zero_iff_dvd]
  exact q13 h n 0 residues

/-- A prime coprime to the fixed summand excludes at most two classes modulo p². -/
theorem q22 {m p a : ℕ} (hp : p.Prime) (hp₂ : 2 < p)
    (ha : ¬ p ∣ a) (h : m.Coprime (p ^ 2)) (n : ℕ) (residues : Finset ℕ) :
    ((Finset.range n).filter (fun x => x % m ∈ residues ∧ p ^ 2 ∣ x ^ 2 + a ^ 2)).card
      ≤ 2 * (residues.card * (n / (m * p ^ 2) + 1)) := by
  classical
  let badClass (r : ℕ) :=
    (Finset.range n).filter (fun x => x % m ∈ residues ∧ x ≡ r [MOD p ^ 2])
  have hs : (Finset.range n).filter (fun x => x % m ∈ residues ∧ p ^ 2 ∣ x ^ 2 + a ^ 2) ⊆
      (q4 p a).biUnion badClass := by
    intro x hx
    obtain ⟨hxN, hxR, hxBad⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_biUnion.mpr ⟨x % (p ^ 2),
      (q27 hp.pos).2 hxBad, Finset.mem_filter.mpr ⟨hxN, hxR, ?_⟩⟩
    exact (Nat.mod_modEq _ _).symm
  calc
    _ ≤ ((q4 p a).biUnion badClass).card := Finset.card_le_card hs
    _ ≤ (q4 p a).card * (residues.card * (n / (m * p ^ 2) + 1)) :=
      Finset.card_biUnion_le_card_mul _ _ _ (fun r _ =>
        q13 h n r residues)
    _ ≤ _ := Nat.mul_le_mul_right _ (q14 hp hp₂ ha)

/-- If the interval is shorter than p², each forbidden class contributes at most one. -/
theorem q43 {p a n : ℕ} (hp : p.Prime) (hp₂ : 2 < p)
    (ha : ¬ p ∣ a) (hn : n < p ^ 2) :
    ((Finset.range n).filter (fun x => p ^ 2 ∣ x ^ 2 + a ^ 2)).card ≤ 2 := by
  classical
  let badClass (r : ℕ) := (Finset.range n).filter (fun x => x % (p ^ 2) = r)
  have hs : (Finset.range n).filter (fun x => p ^ 2 ∣ x ^ 2 + a ^ 2) ⊆
      (q4 p a).biUnion badClass := by
    intro x hx
    obtain ⟨hxN, hxBad⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_biUnion.mpr ⟨x % (p ^ 2), (q27 hp.pos).2 hxBad,
      Finset.mem_filter.mpr ⟨hxN, rfl⟩⟩
  calc
    _ ≤ ((q4 p a).biUnion badClass).card := Finset.card_le_card hs
    _ ≤ (q4 p a).card * 1 := Finset.card_biUnion_le_card_mul _ _ _ (fun r _ => by
      have hclass := q35 (p ^ 2) n r
      rw [Nat.div_eq_of_lt hn, Nat.zero_add] at hclass
      exact hclass)
    _ ≤ 2 := by simpa using q14 hp hp₂ ha

end A256271

open scoped BigOperators

namespace A256271

private lemma q77 (x : ℝ) (hx : 0 ≤ x) :
    (2 * (x + 1) - 1) / (2 * (x + 1) + 1) ≤
      (2 * (x + 1) / (2 * (x + 1) + 1)) ^ 2 := by
  have h : 0 < 2 * (x + 1) + 1 := by linarith
  rw [div_pow]
  apply (div_le_div_iff₀ h (pow_pos h 2)).2
  nlinarith

private lemma q73 (k : ℕ) :
    (∏ j ∈ Finset.range k, (2 * ((j : ℝ) + 1) - 1) / (2 * ((j : ℝ) + 1) + 1)) =
      1 / (2 * (k : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.prod_range_succ, ih, Nat.cast_succ]
      have hi : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
      have hj : 2 * ((k : ℝ) + 1) + 1 ≠ 0 := by positivity
      field_simp
      ring

/-- The squared product over the first k positive odd integers greater than one. -/
theorem q61 (k : ℕ) :
    1 / (2 * (k : ℝ) + 1) ≤
      (∏ j ∈ Finset.range k, 2 * ((j : ℝ) + 1) / (2 * ((j : ℝ) + 1) + 1)) ^ 2 := by
  rw [← q73 k, ← Finset.prod_pow]
  refine Finset.prod_le_prod (fun j _ => ?_) (fun j _ => q77 j (by positivity))
  exact div_nonneg (by linarith [show 0 ≤ (j : ℝ) by positivity]) (by positivity)

private lemma q64 (x : ℝ) (hx : 3 ≤ x) :
    (((x - 2) * (x + 2)) / x ^ 2) ^ 2 ≤ 1 - 6 / x ^ 2 := by
  have hx₀ : 0 < x := by linarith
  have hx₂ : 0 < x ^ 2 := by positivity
  rw [div_pow, ← div_self (ne_of_gt hx₂), ← sub_div]
  apply (div_le_div_iff₀ (pow_pos hx₂ 2) hx₂).2
  have hsq : 8 ≤ x ^ 2 := by nlinarith [sq_nonneg (x - 3)]
  have hmul : 0 ≤ (x ^ 2 - 8) * x ^ 2 := mul_nonneg (sub_nonneg.mpr hsq) (sq_nonneg _)
  nlinarith only [hmul]

private lemma q50 (k : ℕ) :
    (∏ j ∈ Finset.range k, (((j : ℝ) + 1) * ((j : ℝ) + 5)) / ((j : ℝ) + 3)^2) =
      (((k : ℝ) + 3) * ((k : ℝ) + 4)) / (6 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rw [Finset.prod_range_succ, ih, Nat.cast_succ]
      have h₁ : (k : ℝ) + 1 ≠ 0 := by positivity
      have h₂ : (k : ℝ) + 2 ≠ 0 := by positivity
      have h₃ : (k : ℝ) + 3 ≠ 0 := by positivity
      have h₄ : (k : ℝ) + 1 + 1 ≠ 0 := by positivity
      have h₅ : (k : ℝ) + 1 + 2 ≠ 0 := by positivity
      field_simp
      ring

/-- A uniform lower bound for the correction factors in the small-prime sieve. -/
theorem q51 (k : ℕ) :
    (1 / 36 : ℝ) ≤ ∏ j ∈ Finset.range k, (1 - 6 / ((j : ℝ) + 3) ^ 2) := by
  have hpoint (j : ℕ) :
      ((((j : ℝ) + 1) * ((j : ℝ) + 5)) / ((j : ℝ) + 3)^2)^2 ≤
        1 - 6 / ((j : ℝ) + 3)^2 := by
    convert q64 ((j : ℝ) + 3) (by linarith [show 0 ≤ (j : ℝ) by positivity]) using 1
    ring
  have hr := Finset.prod_le_prod (s := Finset.range k) (fun _ _ => sq_nonneg _) (fun j _ => hpoint j)
  rw [Finset.prod_pow, q50] at hr
  refine le_trans ?_ hr
  have hfrac : (1 / 6 : ℝ) ≤ (((k : ℝ) + 3) * ((k : ℝ) + 4)) /
      (6 * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [show 0 ≤ (k : ℝ) by positivity]
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (1 / 6 : ℝ)) hfrac 2
  norm_num at hs ⊢
  exact hs

/-- Passing from all odd numbers to a subset only increases the sieve product. -/
theorem q37 (s : Finset ℕ) (z : ℕ) (hz : 0 < z)
    (hs : ∀ p ∈ s, 3 ≤ p ∧ p ≤ z ∧ p % 2 = 1) :
    1 / (z : ℝ) ≤ (∏ p ∈ s, (1 - 1 / (p : ℝ))) ^ 2 := by
  let k := (z - 1) / 2
  let odd : ℕ ↪ ℕ := ⟨fun n => 2 * n + 3, by
    intro m n h
    change 2 * m + 3 = 2 * n + 3 at h
    omega⟩
  let t := (Finset.range k).map odd
  have hsub : s ⊆ t := by
    intro p hp
    obtain ⟨hp₁, hp₂, hp₃⟩ := hs p hp
    refine Finset.mem_map.mpr ⟨(p - 3) / 2, Finset.mem_range.mpr ?_, ?_⟩
    · dsimp [k]
      omega
    · change 2 * ((p - 3) / 2) + 3 = p
      omega
  have hge (p : ℕ) (hp : p ∈ t) : 1 ≤ (p : ℝ) := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hp
    have h : 1 ≤ odd j := by change 1 ≤ 2*j+3; omega
    exact_mod_cast h
  have hbound := Finset.prod_le_prod_of_subset_of_le_one
    (f := fun p : ℕ => 1 - 1 / (p : ℝ)) hsub
    (fun p hp => sub_nonneg.mpr ((div_le_iff₀ (by linarith [hge p hp])).2
      (by simpa using hge p hp)))
    (fun p hp _ => sub_le_self _ (div_nonneg zero_le_one (by linarith [hge p hp])))
  have hprod : (∏ p ∈ t, (1 - 1 / (p : ℝ))) =
      ∏ j ∈ Finset.range k, 2 * ((j : ℝ) + 1) / (2 * ((j : ℝ) + 1) + 1) := by
    dsimp only [t]
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun j _ => ?_
    change 1 - 1 / ((2 * j + 3 : ℕ) : ℝ) = _
    push_cast
    have hj₁ : (2 : ℝ) * (j : ℝ) + 3 ≠ 0 := by positivity
    have hj₂ : (2 : ℝ) * ((j : ℝ) + 1) + 1 ≠ 0 := by positivity
    field_simp
    ring
  rw [hprod] at hbound
  have hn : 2 * k + 1 ≤ z := by dsimp [k]; omega
  have hdiv : 1 / (z : ℝ) ≤ 1 / (2 * (k : ℝ) + 1) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast hn
  exact (hdiv.trans (q61 k)).trans
    (pow_le_pow_left₀ (Finset.prod_nonneg fun _ _ => by positivity) hbound 2)

/-- Passing from all integers to a subset only increases the correction product. -/
theorem q25 (s : Finset ℕ) (z : ℕ)
    (hs : ∀ p ∈ s, 3 ≤ p ∧ p ≤ z) :
    (1 / 36 : ℝ) ≤ ∏ p ∈ s, (1 - 6 / (p : ℝ) ^ 2) := by
  let k := z - 2
  let shift : ℕ ↪ ℕ := ⟨fun n => n + 3, by
    intro m n h
    change m + 3 = n + 3 at h
    omega⟩
  let t := (Finset.range k).map shift
  have hsub : s ⊆ t := by
    intro p hp
    obtain ⟨hp₁, hp₂⟩ := hs p hp
    refine Finset.mem_map.mpr ⟨p - 3, Finset.mem_range.mpr ?_, ?_⟩
    · dsimp [k]
      omega
    · change p - 3 + 3 = p
      omega
  have hge (p : ℕ) (hp : p ∈ t) : 3 ≤ (p : ℝ) := by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hp
    have h : 3 ≤ shift j := by change 3 ≤ j+3; omega
    exact_mod_cast h
  have hbound := Finset.prod_le_prod_of_subset_of_le_one
    (f := fun p : ℕ => 1 - 6 / (p : ℝ) ^ 2) hsub
    (fun p hp => sub_nonneg.mpr
      ((div_le_iff₀ (by have := hge p hp; positivity)).2
        (by nlinarith [hge p hp, sq_nonneg ((p : ℝ) - 3)])))
    (fun p _ _ => sub_le_self _ (by positivity))
  have hprod : (∏ p ∈ t, (1 - 6 / (p : ℝ) ^ 2)) =
      ∏ j ∈ Finset.range k, (1 - 6 / ((j : ℝ) + 3) ^ 2) := by
    dsimp only [t]
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun j _ => ?_
    change 1 - 6 / ((j + 3 : ℕ) : ℝ) ^ 2 = _
    simp
  rw [hprod] at hbound
  exact (q51 k).trans hbound

/-- Combining the local density estimates gives ρ² ≥ 1 / (72² z). -/
theorem q55 (s : Finset ℕ) (z : ℕ) (hz : 0 < z) (h₂ : 2 ∈ s)
    (hodd : ∀ p ∈ s.erase 2, 3 ≤ p ∧ p ≤ z ∧ p % 2 = 1)
    (density : ℕ → ℝ) (hd₂ : 1 / 2 ≤ density 2)
    (hd : ∀ p ∈ s.erase 2, 1 - 1 / (p : ℝ) - 4 / (p : ℝ)^2 ≤ density p) :
    1 / (5184 * (z : ℝ)) ≤ (∏ p ∈ s, density p)^2 := by
  let unitFactor (p : ℕ) := 1 - 1 / (p : ℝ)
  let correction (p : ℕ) := 1 - 6 / (p : ℝ)^2
  let odds := s.erase 2
  have hge (p : ℕ) (hp : p ∈ odds) : 3 ≤ (p : ℝ) := by exact_mod_cast (hodd p hp).1
  have hu (p : ℕ) (hp : p ∈ odds) : 0 ≤ unitFactor p := by
    have hp₀ : 0 < (p : ℝ) := by linarith [hge p hp]
    exact sub_nonneg.mpr ((div_le_iff₀ hp₀).2 (by linarith [hge p hp]))
  have hc (p : ℕ) (hp : p ∈ odds) : 0 ≤ correction p := by
    have hp₀ : 0 < (p : ℝ) := by linarith [hge p hp]
    exact sub_nonneg.mpr ((div_le_iff₀ (pow_pos hp₀ 2)).2
      (by nlinarith [hge p hp, sq_nonneg ((p : ℝ) - 3)]))
  have hfactor (p : ℕ) (hp : p ∈ odds) :
      unitFactor p * correction p ≤ density p := by
    have hp₀ : 0 < (p : ℝ) := by linarith [hge p hp]
    calc
      unitFactor p * correction p =
          (1 - 1 / (p : ℝ) - 4 / (p : ℝ)^2) -
            (2 * (p : ℝ) - 6) / (p : ℝ)^3 := by
        dsimp [unitFactor, correction]
        field_simp
        ring
      _ ≤ 1 - 1 / (p : ℝ) - 4 / (p : ℝ)^2 :=
        sub_le_self _ (div_nonneg (by linarith [hge p hp]) (pow_nonneg hp₀.le 3))
      _ ≤ density p := hd p hp
  let U := ∏ p ∈ odds, unitFactor p
  let C := ∏ p ∈ odds, correction p
  let D := ∏ p ∈ odds, density p
  have hU : 0 ≤ U := Finset.prod_nonneg hu
  have hC : 1 / 36 ≤ C := q25 odds z
    (fun p hp => ⟨(hodd p hp).1, (hodd p hp).2.1⟩)
  have hD : U * C ≤ D := by
    dsimp only [U, C, D]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun p hp => mul_nonneg (hu p hp) (hc p hp)) hfactor
  have hD₀ : 0 ≤ D := (mul_nonneg hU (by linarith)).trans hD
  have htotal : U / 72 ≤ ∏ p ∈ s, density p := by
    rw [← Finset.mul_prod_erase s density h₂]
    calc
      U / 72 = (1 / 2) * (U * (1 / 36)) := by ring
      _ ≤ (1 / 2) * (U * C) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC hU) (by positivity)
      _ ≤ (1 / 2) * D := mul_le_mul_of_nonneg_left hD (by positivity)
      _ ≤ density 2 * D := mul_le_mul_of_nonneg_right hd₂ hD₀
  have hU₂ : 1 / (z : ℝ) ≤ U^2 := q37 odds z hz hodd
  have hz₀ : (z : ℝ) ≠ 0 := by exact_mod_cast hz.ne'
  calc
    1 / (5184 * (z : ℝ)) = (1 / (z : ℝ)) / (72 : ℝ)^2 := by
      field_simp
      ring
    _ ≤ U^2 / (72 : ℝ)^2 := div_le_div_of_nonneg_right hU₂ (by positivity)
    _ = (U / 72)^2 := (div_pow U 72 2).symm
    _ ≤ _ := pow_le_pow_left₀ (div_nonneg hU (by positivity)) htotal 2

end A256271

open scoped BigOperators

namespace A256271

noncomputable def q3 (z a b : ℕ) : ℝ :=
  ((q2 (Nat.primesLE z) a b).card : ℝ) / (q0 (Nat.primesLE z) : ℝ)

theorem q45 {z : ℕ} (hz : 2 ≤ z) (a b : ℕ) :
    1 / (5184 * (z : ℝ)) ≤ q3 z a b ^ 2 := by
  let s := Nat.primesLE z
  let d (p : ℕ) := ((q2 {p} a b).card : ℝ) / (p : ℝ)^2
  have hp (p : ℕ) (h : p ∈ s) := (Nat.mem_primesLE.mp h).2
  have h2 : 2 ∈ s := Nat.mem_primesLE.mpr ⟨hz, Nat.prime_two⟩
  have hodd (p : ℕ) (h : p ∈ s.erase 2) : 3 ≤ p ∧ p ≤ z ∧ p % 2 = 1 := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp h
    have hle := (hp p hmem).two_le
    exact ⟨by omega, (Nat.mem_primesLE.mp hmem).1, (hp p hmem).eq_two_or_odd.resolve_left hne⟩
  have hd2 : 1 / 2 ≤ d 2 := by
    have h : (2 : ℝ) ≤ ((q2 {2} a b).card : ℝ) := by
      exact_mod_cast q38 a b
    dsimp [d]
    norm_num
    linarith
  have hd (p : ℕ) (h : p ∈ s.erase 2) :
      1 - 1 / (p : ℝ) - 4 / (p : ℝ)^2 ≤ d p := by
    have hmem := Finset.mem_of_mem_erase h
    have hpos : 0 < (p : ℝ) := by exact_mod_cast (hp p hmem).pos
    have hcount := q39 (hp p hmem) (hodd p h).1 a b
    have hcountR : (p : ℝ)^2 ≤ ((q2 {p} a b).card : ℝ) + p + 4 := by
      exact_mod_cast hcount
    dsimp [d]
    apply (le_div_iff₀ (pow_pos hpos 2)).2
    calc
      (1 - 1 / (p : ℝ) - 4 / (p : ℝ)^2) * (p : ℝ)^2 =
          (p : ℝ)^2 - p - 4 := by field_simp
      _ ≤ _ := by linarith
  have hprod : (∏ p ∈ s, d p) = q3 z a b := by
    simp only [d, q3, Finset.prod_div_distrib]
    change (∏ p ∈ s, ((q2 {p} a b).card : ℝ)) / ∏ p ∈ s, (p : ℝ) ^ 2 =
      ((q2 s a b).card : ℝ) / (q0 s : ℝ)
    rw [q66 s hp, q0]
    simp only [Nat.cast_prod, Nat.cast_pow]
  rw [← hprod]
  exact q55 s z (by omega) h2 hodd d hd2 hd

theorem q44 (z : ℕ) : q0 (Nat.primesLE z) ≤ 16 ^ z := by
  calc
    q0 (Nat.primesLE z) = (primorial z) ^ 2 := by
      simp [q0, primorial, Nat.primesLE, Nat.primesBelow, Finset.prod_pow]
    _ ≤ (4 ^ z) ^ 2 := Nat.pow_le_pow_left (primorial_le_four_pow z) 2
    _ = 16 ^ z := by rw [← pow_mul, mul_comm z, pow_mul]; norm_num

def q5 (z a : ℕ) : Finset ℕ := a.primeFactors.filter (z < ·)

theorem q40 (z : ℕ) {a : ℕ} (ha : 0 < a) :
    z ^ (q5 z a).card ≤ a := by
  have hd : (∏ p ∈ q5 z a, p) ∣ a := by
    apply Dvd.dvd.trans _ (Nat.prod_primeFactors_dvd a)
    exact Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)
  have hb : (∏ _p ∈ q5 z a, z) ≤ ∏ p ∈ q5 z a, p := by
    exact Finset.prod_le_prod' fun p hp => (Finset.mem_filter.mp hp).2.le
  simpa using hb.trans (Nat.le_of_dvd ha hd)

private theorem q16 {z p : ℕ} (hp : p.Prime) (hz : z < p) :
    (q0 (Nat.primesLE z)).Coprime p := by
  rw [q0, Nat.coprime_prod_left_iff]
  intro q hq
  obtain ⟨hqz, hqp⟩ := Nat.mem_primesLE.mp hq
  exact (Nat.coprime_primes hqp hp).mpr (by omega) |>.pow_left 2

private theorem q36 {z t : ℕ} (hz : 0 < z) :
    (∑ i ∈ Finset.Ioc z t, ((i : ℝ)^2)⁻¹) ≤ (z : ℝ)⁻¹ := by
  by_cases hzt : z ≤ t
  · have h : (∑ i ∈ Finset.Ioc z t, ((i : ℝ)^2)⁻¹) ≤
        (z : ℝ)⁻¹ - (t : ℝ)⁻¹ := by
      induction t, hzt using Nat.le_induction with
      | base => simp
      | succ t ht ih =>
          rw [Finset.sum_Ioc_succ_top ht]
          apply (add_le_add_left ih _).trans
          have ht' : 0 < (t : ℝ) := by exact_mod_cast (hz.trans_le ht)
          push_cast
          field_simp
          linarith
    exact h.trans (sub_le_self _ (by positivity))
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity

private lemma q28 (r n m q : ℕ) (hm : 0 < m) (hq : 0 < q) :
    ((r * (n / (m * q) + 1) : ℕ) : ℝ) ≤
      ((r : ℝ) / m) * ((n : ℝ) / q + m) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hdiv := Nat.cast_div_le (α := ℝ) (m := n) (n := m*q)
  push_cast at hdiv ⊢
  calc
    _ ≤ (r : ℝ) * ((n : ℝ) / ((m : ℝ) * q) + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hdiv 1) (by positivity)
    _ = _ := by field_simp

private lemma q76 (r n m : ℕ) (hm : 0 < m) :
    ((r : ℝ) / m) * ((n : ℝ) - m) ≤ ((n / m * r : ℕ) : ℝ) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hn := Nat.mod_add_div n m
  have hmod := Nat.mod_lt n hm
  have hh : n ≤ m * (n / m) + m := by omega
  have hh' : (n : ℝ) ≤ (m : ℝ) * ((n / m : ℕ) : ℝ) + m := by exact_mod_cast hh
  rw [div_mul_eq_mul_div, div_le_iff₀ hm']
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left (show (n : ℝ) - m ≤
    (m : ℝ) * ((n / m : ℕ) : ℝ) by linarith) (Nat.cast_nonneg (α := ℝ) r)]

private theorem q11 (z : ℕ) : 0 < q0 (Nat.primesLE z) :=
  Finset.prod_pos fun _p hp => pow_pos (Nat.mem_primesLE.mp hp).2.pos 2

noncomputable def q17 (z a b n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter (fun x => x % q0 (Nat.primesLE z) ∈
    q2 (Nat.primesLE z) a b)

theorem q56 (z a b n : ℕ) :
    q3 z a b * ((n : ℝ) - q0 (Nat.primesLE z)) ≤
      (q17 z a b n).card := by
  classical
  let m := q0 (Nat.primesLE z)
  let res := q2 (Nat.primesLE z) a b
  have h := q42 (q11 z) n res
    (fun r hr => (q10.mp hr).1)
  exact (q76 res.card n m (q11 z)).trans
    (by exact_mod_cast h)

private noncomputable def q29 (z a b n d p : ℕ) : Finset ℕ := by
  classical
  exact (q17 z a b n).filter (fun x => p ^ 2 ∣ x ^ 2 + d ^ 2)

private theorem q75 {z a b n d p : ℕ} (hp : p.Prime) (hz : z < p)
    (hd : p ∣ d) :
    ((q29 z a b n d p).card : ℝ) ≤ q3 z a b *
      ((n : ℝ) / p + q0 (Nat.primesLE z)) := by
  classical
  let m := q0 (Nat.primesLE z)
  let res := q2 (Nat.primesLE z) a b
  have he : q29 z a b n d p =
      (Finset.range n).filter (fun x => x % m ∈ res ∧ p ^ 2 ∣ x ^ 2 + d ^ 2) := by
    ext x
    simp [q29, q17, m, res, and_assoc]
  have hc := q23 hp hd (q16 hp hz) n res
  rw [← he] at hc
  exact (by exact_mod_cast hc : ((q29 z a b n d p).card : ℝ) ≤
    ((res.card * (n / (m*p) + 1) : ℕ) : ℝ)).trans
    (q28 res.card n m p (q11 z) hp.pos)

private theorem q58 {z a b n d p : ℕ} (hp : p.Prime) (hz : z < p)
    (h₂ : 2 ≤ z) (hd : ¬ p ∣ d) :
    ((q29 z a b n d p).card : ℝ) ≤ 2 * (q3 z a b *
      ((n : ℝ) / (p : ℝ)^2 + q0 (Nat.primesLE z))) := by
  classical
  let m := q0 (Nat.primesLE z)
  let res := q2 (Nat.primesLE z) a b
  have he : q29 z a b n d p =
      (Finset.range n).filter (fun x => x % m ∈ res ∧ p ^ 2 ∣ x ^ 2 + d ^ 2) := by
    ext x
    simp [q29, q17, m, res, and_assoc]
  have hcop := (q16 hp hz).pow_right 2
  have hc := q22 hp (h₂.trans_lt hz) hd hcop n res
  rw [← he] at hc
  calc
    _ ≤ 2 * ((res.card * (n / (m * p ^ 2) + 1) : ℕ) : ℝ) := by exact_mod_cast hc
    _ ≤ _ := by
      have hh := q28 res.card n m (p^2) (q11 z)
        (Nat.pow_pos hp.pos)
      rw [Nat.cast_pow] at hh
      exact mul_le_mul_of_nonneg_left hh (by positivity)

private theorem q68 {z a b n d p : ℕ} (hp : p.Prime) (hz : z < p)
    (h₂ : 2 ≤ z) (hd : ¬ p ∣ d) (hn : n < p ^ 2) :
    (q29 z a b n d p).card ≤ 2 := by
  classical
  refine (Finset.card_le_card ?_).trans (q43 hp (h₂.trans_lt hz) hd hn)
  intro x hx
  have hxp := Finset.mem_filter.mp hx
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxp.1).1, hxp.2⟩

private theorem q20 {s : Finset ℕ} {t : ℕ → Finset ℕ}
    {f : ℕ → ℝ} (h : ∀ p ∈ s, ((t p).card : ℝ) ≤ f p) :
    ((s.biUnion t).card : ℝ) ≤ ∑ p ∈ s, f p := by
  calc
    _ ≤ ((∑ p ∈ s, (t p).card : ℕ) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ _ := by push_cast; exact Finset.sum_le_sum h

private theorem q53 (z a b : ℕ) : 0 ≤ q3 z a b := by
  unfold q3
  positivity

private theorem q48 {z a b n d : ℕ} (hz : 0 < z) :
    (((q5 z d).biUnion (q29 z a b n d)).card : ℝ) ≤
      q3 z a b * ((q5 z d).card : ℝ) *
        ((n : ℝ) / z + q0 (Nat.primesLE z)) := by
  let s := q5 z d
  have hρ := q53 z a b
  have hz' : 0 < (z : ℝ) := by exact_mod_cast hz
  calc
    _ ≤ ∑ _p ∈ s, q3 z a b *
          ((n : ℝ) / z + q0 (Nat.primesLE z)) := by
      apply q20
      intro p hp
      obtain ⟨hp', hpz⟩ := Finset.mem_filter.mp hp
      obtain ⟨hPrime, hDvd, _⟩ := Nat.mem_primeFactors.mp hp'
      have hzp : (z : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpz.le
      exact (q75 hPrime hpz hDvd).trans <|
        mul_le_mul_of_nonneg_left (add_le_add_left
          (div_le_div_of_nonneg_left (by positivity) hz' hzp) _) hρ
    _ = _ := by simp [s, nsmul_eq_mul]; ring

private def q46 (z n d : ℕ) : Finset ℕ :=
  (Finset.Ioc z n.sqrt).filter (fun p => p.Prime ∧ ¬p ∣ d)

private theorem q62 {z a b n d : ℕ} (hz : 2 ≤ z) :
    (((q46 z n d).biUnion (q29 z a b n d)).card : ℝ) ≤
      2 * q3 z a b *
        ((n : ℝ) / z + (n.sqrt : ℝ) * q0 (Nat.primesLE z)) := by
  let s := q46 z n d
  let m := q0 (Nat.primesLE z)
  let ρ := q3 z a b
  have hρ := q53 z a b
  have hsum : (∑ p ∈ s, ((p : ℝ)^2)⁻¹) ≤ (z : ℝ)⁻¹ := by
    apply le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_)
      (q36 (t := n.sqrt) (by omega))
    intro p _ _
    positivity
  have hsNat : s.card ≤ n.sqrt := by
    apply le_trans (Finset.card_le_card (Finset.filter_subset _ _))
    simp
  have hs : (s.card : ℝ) ≤ (n.sqrt : ℕ) := by exact_mod_cast hsNat
  calc
    _ ≤ ∑ p ∈ s, 2 * ρ * ((n : ℝ) / (p : ℝ)^2 + m) := by
      apply q20
      intro p hp
      obtain ⟨hmem, hPrime, hDvd⟩ := Finset.mem_filter.mp hp
      have hzp := (Finset.mem_Ioc.mp hmem).1
      simpa only [mul_assoc] using
        (q58 (a := a) (b := b) (n := n) hPrime hzp hz hDvd)
    _ = 2 * ρ * ((n : ℝ) * (∑ p ∈ s, ((p : ℝ)^2)⁻¹) + s.card * (m : ℝ)) := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
        div_eq_mul_inv, nsmul_eq_mul]
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hsum (by positivity))
          (mul_le_mul_of_nonneg_right hs (by positivity))) (by positivity)

private def q54 (z n d : ℕ) : Finset ℕ :=
  (Nat.primesLE (2*n)).filter (fun p => z < p ∧ n.sqrt < p ∧ ¬p ∣ d)

private theorem q74 {z a b n d : ℕ} (hz : 2 ≤ z) :
    (((q54 z n d).biUnion (q29 z a b n d)).card : ℝ) ≤
      2 * (Nat.primeCounting (2*n) : ℝ) := by
  have h := Finset.card_biUnion_le_card_mul (q54 z n d)
    (q29 z a b n d) 2 (fun p hp => by
      obtain ⟨hmem, hpz, hpn, hd⟩ := Finset.mem_filter.mp hp
      exact q68 (Nat.mem_primesLE.mp hmem).2 hpz hz hd (Nat.sqrt_lt'.mp hpn))
  have hs : (q54 z n d).card ≤ Nat.primeCounting (2*n) := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  have h' := h.trans (Nat.mul_le_mul_right 2 hs)
  rw [Nat.mul_comm _ 2] at h'
  exact_mod_cast h'

private noncomputable def q19 (z a b n d : ℕ) : Finset ℕ := by
  classical
  exact (q17 z a b n).filter (fun x => ¬Squarefree (x^2 + d^2))

private theorem q24 {z a b n d : ℕ} (hz : 2 ≤ z) (hd0 : 0 < d)
    (hdn : d ≤ n) (hd : d = a ∨ d = b) :
    ((q19 z a b n d).card : ℝ) ≤
      q3 z a b * ((q5 z d).card : ℝ) *
        ((n : ℝ) / z + q0 (Nat.primesLE z)) +
      2 * q3 z a b * ((n : ℝ) / z +
        (n.sqrt : ℝ) * q0 (Nat.primesLE z)) +
      2 * (Nat.primeCounting (2*n) : ℝ) := by
  classical
  let exc := (q5 z d).biUnion (q29 z a b n d)
  let mid := (q46 z n d).biUnion (q29 z a b n d)
  let far := (q54 z n d).biUnion (q29 z a b n d)
  have hsub : q19 z a b n d ⊆ exc ∪ mid ∪ far := by
    intro x hx
    obtain ⟨hxPrefix, hxBad⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxN, hxRes⟩ := Finset.mem_filter.mp hxPrefix
    simp only [Nat.squarefree_iff_prime_squarefree, not_forall, not_not] at hxBad
    obtain ⟨p, hp, hpD⟩ := hxBad
    have hpD' : p^2 ∣ x^2+d^2 := by simpa only [pow_two] using hpD
    have hxAt : x ∈ q29 z a b n d p := Finset.mem_filter.mpr ⟨hxPrefix, hpD'⟩
    have hpz : z < p := by
      by_contra! hle
      have hm := (q18 (Nat.primesLE z)
        (fun q hq => (Nat.mem_primesLE.mp hq).2) a b x).mp hxRes p
        (Nat.mem_primesLE.mpr ⟨hle, hp⟩)
      rcases hd with rfl | rfl
      · exact hm.1 hpD'
      · exact hm.2 hpD'
    by_cases hpF : p ∣ d
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr
          ⟨hp.mem_primeFactors hpF hd0.ne', hpz⟩, hxAt⟩))
    · by_cases hpMid : p ≤ n.sqrt
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr
            ⟨Finset.mem_Ioc.mpr ⟨hpz, hpMid⟩, hp, hpF⟩, hxAt⟩))
      · have hxLe := (Finset.mem_range.mp hxN).le
        have hsum : x^2 + d^2 ≤ (2*n)^2 := by
          nlinarith [Nat.pow_le_pow_left hxLe 2, Nat.pow_le_pow_left hdn 2]
        have hdpos : 0 < x^2 + d^2 := by positivity
        have hpLe : p ≤ 2*n := by
          by_contra! hh
          have hpow := Nat.pow_lt_pow_left hh (by decide : 2 ≠ 0)
          exact (not_lt_of_ge ((Nat.le_of_dvd hdpos hpD').trans hsum)) hpow
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨p, Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpLe, hp⟩,
            hpz, lt_of_not_ge hpMid, hpF⟩, hxAt⟩)
  have hNat : (q19 z a b n d).card ≤ exc.card + mid.card + far.card :=
    (Finset.card_le_card hsub).trans <| (Finset.card_union_le _ _).trans <|
      Nat.add_le_add_right (Finset.card_union_le _ _) _
  calc
    _ ≤ (exc.card : ℝ) + mid.card + far.card := by exact_mod_cast hNat
    _ ≤ _ := add_le_add (add_le_add (q48 (by omega))
      (q62 hz)) (q74 hz)

def q8 (a b n : ℕ) : Finset ℕ :=
  (Finset.range n).filter fun x => Squarefree (x^2 + a^2) ∧ Squarefree (x^2 + b^2)

/-- The finite sieve bound. The error terms track the large factors, the partial
    blocks in the CRT count, and the primes whose squares exceed the interval. -/
theorem q32 {a b n z : ℕ} (ha : 0 < a) (hb : 0 < b)
    (han : a ≤ n) (hbn : b ≤ n) (hz : 2 ≤ z) :
    let ρ := q3 z a b
    let m := (q0 (Nat.primesLE z) : ℝ)
    let e := ((q5 z a).card : ℝ) + ((q5 z b).card : ℝ)
    ρ * ((n : ℝ) - (e + 4) * ((n : ℝ) / z) -
      (1 + e + 4 * (n.sqrt : ℝ)) * m) - 4 * (Nat.primeCounting (2*n) : ℝ)
      ≤ (q8 a b n).card := by
  classical
  let pref := q17 z a b n
  let P (x : ℕ) := Squarefree (x^2 + a^2) ∧ Squarefree (x^2 + b^2)
  have hGood : (pref.filter P).card ≤ (q8 a b n).card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hxp, hxP⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxp).1, hxP⟩
  have hSub : pref.filter (fun x => ¬ P x) ⊆
      q19 z a b n a ∪ q19 z a b n b := by
    intro x hx
    obtain ⟨hxp, hxP⟩ := Finset.mem_filter.mp hx
    by_cases hxa : Squarefree (x^2 + a^2)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxp, fun hxb => hxP ⟨hxa, hxb⟩⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxp, hxa⟩)
  have hSum := Finset.card_filter_add_card_filter_not (s := pref) P
  have hBad := (Finset.card_le_card hSub).trans (Finset.card_union_le _ _)
  have hTotal : pref.card ≤ (q8 a b n).card + (q19 z a b n a).card +
      (q19 z a b n b).card := by omega
  have hTotalR : (pref.card : ℝ) ≤ (q8 a b n).card +
      (q19 z a b n a).card + (q19 z a b n b).card := by exact_mod_cast hTotal
  have hA := q24 hz ha han (d := a) (b := b) (.inl rfl)
  have hB := q24 hz hb hbn (d := b) (a := a) (.inr rfl)
  have hPre := q56 z a b n
  dsimp only
  change ((q17 z a b n).card : ℝ) ≤ _ at hTotalR
  linarith only [hPre, hA, hB, hTotalR]

end A256271

open Filter
open scoped BigOperators

namespace A256271

private noncomputable def q1 : ℝ := 4 * Real.log 16 + 1

private lemma q15 : 1 ≤ q1 := by
  have h : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  unfold q1
  linarith

private lemma q33 : 0 < q1 := by
  linarith [q15]

private noncomputable def q78 (n : ℕ) : ℕ := ⌊Real.log n / q1⌋₊

private noncomputable def q12 (n : ℕ) : ℝ := (n : ℝ) ^ (1 / 4 : ℝ)

private theorem q67 (n : ℕ) (hn : 1 < n)
    (h : 2 * q1 * (Real.exp (128 * q1) + 64) ≤ Real.log n) :
    let z := q78 n
    64 ≤ z ∧ Real.log n / (2 * q1) ≤ (z : ℝ) ∧ (z : ℝ) ≤ Real.log n ∧
      128 * q1 ≤ Real.log z ∧
      (q0 (Nat.primesLE z) : ℝ) ≤ q12 n := by
  let z := q78 n
  let s := Real.log (n : ℝ)
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < s := Real.log_pos hn'
  have hc := q33
  have hc1 := q15
  have hu : (z : ℝ) ≤ s / q1 := Nat.floor_le (div_nonneg hs.le hc.le)
  have hl : s / q1 < (z : ℝ) + 1 := Nat.lt_floor_add_one _
  have hdiv : Real.exp (128 * q1) + 64 ≤ s / (2 * q1) := by
    exact (le_div_iff₀ (by positivity)).2 (by linarith [h])
  have hexp := Real.exp_pos (128 * q1)
  have hzhalf : s / (2 * q1) ≤ (z : ℝ) := by
    have heq : s / (2 * q1) = (s / q1) / 2 := by field_simp
    linarith
  have hz64 : 64 ≤ z := by
    have hR : (64 : ℝ) ≤ (z : ℝ) := by linarith
    exact_mod_cast hR
  have hlog : 128 * q1 ≤ Real.log z := by
    have hle : Real.exp (128 * q1) ≤ (z : ℝ) := by linarith
    have hg := Real.log_le_log hexp hle
    rwa [Real.log_exp] at hg
  have hzlog : (z : ℝ) ≤ s := hu.trans (div_le_self hs.le hc1)
  refine ⟨hz64, hzhalf, hzlog, hlog, ?_⟩
  have hm : (q0 (Nat.primesLE z) : ℝ) ≤ (16 : ℝ) ^ z := by
    exact_mod_cast q44 z
  refine hm.trans ((Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos (by positivity) _)).1 ?_)
  change Real.log ((16 : ℝ) ^ z) ≤ Real.log ((n : ℝ) ^ (1 / 4 : ℝ))
  rw [Real.log_pow, Real.log_rpow (show 0 < (n : ℝ) by positivity)]
  have hcz := (le_div_iff₀ hc).mp hu
  have hmul := mul_le_mul_of_nonneg_left (show 4 * Real.log 16 ≤ q1 by
    unfold q1
    linarith) (Nat.cast_nonneg (α := ℝ) z)
  linarith

private theorem q47 {z n a : ℕ} (hz : 1 < z)
    (ha : 0 < a) (han : a ≤ n) :
    ((q5 z a).card : ℝ) * Real.log z ≤ Real.log n := by
  have hNat := (q40 z ha).trans han
  have hCast : (z : ℝ) ^ (q5 z a).card ≤ (n : ℝ) := by exact_mod_cast hNat
  have hz' : 0 < (z : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hz)
  have hh := Real.log_le_log (pow_pos hz' _) hCast
  rwa [Real.log_pow] at hh

private theorem q57 {z : ℕ} (hz : 2 ≤ z) (a b : ℕ) :
    1 ≤ 72 * Real.sqrt z * q3 z a b := by
  have hz' : 0 < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hρ : 0 ≤ q3 z a b := by unfold q3; positivity
  apply (sq_le_sq₀ (by positivity) (by positivity : 0 ≤ 72 * Real.sqrt z * q3 z a b)).1
  rw [one_pow, mul_pow, mul_pow, Real.sq_sqrt hz'.le]
  have hh := (div_le_iff₀ (show 0 < 5184 * (z : ℝ) by positivity)).1
    (q45 hz a b)
  linarith

private theorem q60 {n : ℕ} (hn : 1 < n) :
    (Nat.primeCounting (2*n) : ℝ) ≤
      4 * Real.log 4 * (n : ℝ) / Real.log n + Real.sqrt (2 * (n : ℝ)) := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  let primes := Nat.primesLE (2*n)
  let large := primes.filter (n.sqrt < ·)
  let small := primes.filter (fun p => ¬ n.sqrt < p)
  have hPrime (p : ℕ) (hp : p ∈ primes) : p.Prime := (Nat.mem_primesLE.mp hp).2
  have hp₀ (p : ℕ) (hp : p ∈ large) : 0 < (p : ℝ) := by
    exact_mod_cast (hPrime p (Finset.mem_filter.mp hp).1).pos
  have hprodNat : (∏ p ∈ large, p) ≤ primorial (2*n) := by
    rw [primorial_eq_prod_primesLE]
    exact Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
      (fun p hp _ => (hPrime p hp).one_le)
  have hprod : (∏ p ∈ large, (p : ℝ)) ≤ (4 : ℝ) ^ (2*n) := by
    rw [← Nat.cast_prod]
    exact_mod_cast hprodNat.trans (primorial_le_four_pow (2*n))
  have hlog := Real.log_le_log (Finset.prod_pos hp₀) hprod
  rw [Real.log_prod (fun p hp => (hp₀ p hp).ne'), Real.log_pow] at hlog
  have hlarge : (large.card : ℝ) * Real.log n ≤
      2 * ∑ p ∈ large, Real.log (p : ℝ) := by
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp => ?_
    have hsq := Nat.sqrt_lt'.mp (Finset.mem_filter.mp hp).2
    have hsq' : (n : ℝ) ≤ (p : ℝ)^2 := by exact_mod_cast hsq.le
    have hs := Real.log_le_log (show 0 < (n : ℝ) by positivity) hsq'
    simpa [Real.log_pow] using hs
  have hLargeDiv : (large.card : ℝ) ≤ 4 * Real.log 4 * (n : ℝ) / Real.log n := by
    apply (le_div_iff₀ (Real.log_pos hn')).2
    push_cast at hlog
    linarith only [hlarge, hlog]
  have hSmallNat : small.card ≤ n.sqrt := by
    rw [← show (Finset.Icc 1 n.sqrt).card = n.sqrt by simp]
    refine Finset.card_le_card fun p hp => ?_
    obtain ⟨hpm, hpS⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Icc.mpr ⟨(hPrime p hpm).one_le, le_of_not_gt hpS⟩
  have hSmall : (small.card : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
    have hh : (n.sqrt : ℝ)^2 ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le' n
    exact (show (small.card : ℝ) ≤ n.sqrt by exact_mod_cast hSmallNat).trans
      (Real.le_sqrt_of_sq_le (by linarith))
  have hsplit : large.card + small.card = Nat.primeCounting (2*n) :=
    (Finset.card_filter_add_card_filter_not (s := primes) (n.sqrt < ·)).trans
      (Nat.primesLE_card_eq_primeCounting _)
  have hsplitR : (large.card : ℝ) + (small.card : ℝ) = Nat.primeCounting (2*n) := by
    exact_mod_cast hsplit
  calc
    _ = (large.card : ℝ) + (small.card : ℝ) := hsplitR.symm
    _ ≤ _ := add_le_add hLargeDiv hSmall

private theorem q59 (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      1 < n ∧ Real.log n ≤ q12 n ∧
      10000 + 144 * ((k : ℝ) + 1) ≤ q12 n ∧
      2 * q1 * (Real.exp (128 * q1) + 64) ≤ Real.log n ∧
      20000 * (Real.log 4 + 1) ≤ Real.sqrt (Real.log n) := by
  have hpow : Tendsto q12 atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsqrt : Tendsto (fun n : ℕ => Real.sqrt (Real.log (n : ℝ))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp hlog
  have ho := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).bound
    (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_gt_atTop (1 : ℕ), tendsto_natCast_atTop_atTop.eventually ho,
    hpow.eventually_ge_atTop (10000 + 144 * ((k : ℝ) + 1)),
    hlog.eventually_ge_atTop (2 * q1 * (Real.exp (128 * q1) + 64)),
    hsqrt.eventually_ge_atTop (20000 * (Real.log 4 + 1))] with n hn hr ht hc hs
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have ht0 : 0 ≤ q12 n := by unfold q12; positivity
  have hlog0 : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn'.le
  have hr' : Real.log (n : ℝ) ≤ q12 n := by
    change ‖Real.log (n : ℝ)‖ ≤ 1 * ‖q12 n‖ at hr
    simpa only [Real.norm_eq_abs, abs_of_nonneg hlog0, one_mul, abs_of_nonneg ht0] using hr
  exact ⟨hn, hr', ht, hc, hs⟩

/-- The sieve leaves an unbounded number of simultaneous squarefree values,
    uniformly in the two fixed summands in the interval. -/
theorem q31 (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ a b : ℕ, 0 < a → 0 < b → a ≤ n → b ≤ n →
      k < (q8 a b n).card := by
  filter_upwards [q59 k] with n h
  obtain ⟨hn, hst, htLarge, hcLarge, huLarge⟩ := h
  intro a b ha hb han hbn
  let z := q78 n
  let s := Real.log (n : ℝ)
  let t := q12 n
  let u := Real.sqrt s
  let ρ := q3 z a b
  let M := (q0 (Nat.primesLE z) : ℝ)
  let e := ((q5 z a).card : ℝ) + ((q5 z b).card : ℝ)
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hs : 0 < s := Real.log_pos hn'
  have hu : 0 < u := Real.sqrt_pos.mpr hs
  have huSq : u^2 = s := Real.sq_sqrt hs.le
  have ht₁ : 1 ≤ t := by
    have hk : 0 ≤ (k : ℝ) := by positivity
    change 10000 + 144 * ((k : ℝ) + 1) ≤ t at htLarge
    linarith
  have ht : 0 < t := by linarith
  have htSq : t ≤ t^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht₁) ht.le]
  have ht4 : t^4 = (n : ℝ) := by
    dsimp [t, q12]
    rw [← Real.rpow_mul_natCast hn₀.le]
    norm_num
  have hut : u ≤ t := (Real.sqrt_le_iff).2 ⟨ht.le, hst.trans htSq⟩
  have hρ0 : 0 ≤ ρ := by unfold ρ q3; positivity
  have hM₀ : 0 ≤ M := by unfold M; positivity
  obtain ⟨hz64, hzHalf, hzs, hlogz, hM⟩ := q67 n hn hcLarge
  have hz₂ : 2 ≤ z := by omega
  have hz₀ : 0 < (z : ℝ) := by exact_mod_cast (show 0 < z by omega)
  have hz64' : (64 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz64
  have hc := q33
  have hc1 := q15
  have hLargeFactor (d : ℕ) (hd : 0 < d) (hdn : d ≤ n) :
      64 * ((q5 z d).card : ℝ) ≤ (z : ℝ) ∧
      ((q5 z d).card : ℝ) ≤ s := by
    let m := ((q5 z d).card : ℝ)
    have hm : 0 ≤ m := by dsimp [m]; positivity
    have hlog : m * Real.log z ≤ s := q47 (by omega) hd hdn
    have h128 := mul_le_mul_of_nonneg_left hlogz hm
    have h2 := (div_le_iff₀ (show 0 < 2 * q1 by positivity)).1 hzHalf
    have hcancel : q1 * (64 * m) ≤ q1 * (z : ℝ) := by
      linarith only [hlog, h128, h2]
    have hlog1 : 1 ≤ Real.log z := by linarith [hlogz]
    have h1 := mul_le_mul_of_nonneg_left hlog1 hm
    exact ⟨le_of_mul_le_mul_left hcancel hc, by linarith⟩
  have hA := hLargeFactor a ha han
  have hB := hLargeFactor b hb hbn
  have hcoef : e + 4 ≤ (z : ℝ) / 8 := by dsimp [e]; linarith [hA.1, hB.1]
  have hfirst : (e + 4) * ((n : ℝ) / z) ≤ (n : ℝ) / 8 := by
    calc
      _ ≤ ((z : ℝ) / 8) * ((n : ℝ) / z) :=
        mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = _ := by field_simp
  have hsqrt : (n.sqrt : ℝ) ≤ t^2 := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).1
    calc
      (n.sqrt : ℝ)^2 ≤ (n : ℝ) := by exact_mod_cast Nat.sqrt_le' n
      _ = (t^2)^2 := by rw [← pow_mul]; exact ht4.symm
  have hcoefM : 1 + e + 4 * (n.sqrt : ℝ) ≤ 7 * t^2 := by
    have het : e ≤ 2 * t^2 := by dsimp [e]; linarith [hA.2, hB.2, hst, htSq]
    linarith
  have hsecond : (1 + e + 4 * (n.sqrt : ℝ)) * M ≤ (n : ℝ) / 8 := by
    calc
      _ ≤ (7*t^2)*t := mul_le_mul hcoefM hM hM₀ (by positivity)
      _ ≤ _ := by
        have h56 : 56 ≤ t := by linarith [show 0 ≤ (k : ℝ) by positivity]
        nlinarith only [ht4, mul_le_mul_of_nonneg_right h56 (pow_nonneg ht.le 3)]
  have hsqrt2 : Real.sqrt (2 * (n : ℝ)) ≤ 2 * t^2 := by
    apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith only [ht4, sq_nonneg (t^2)]
  let πn := (Nat.primeCounting (2*n) : ℝ)
  have hπ : πn ≤ 4 * Real.log 4 * (n : ℝ) / s + 2 * t^2 :=
    (q60 hn).trans (add_le_add_right hsqrt2 _)
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hπterm₁ : (2304 * u) * (4 * Real.log 4 * (n : ℝ) / s) ≤ (n : ℝ) / 2 := by
    have hEq : (2304 * u) * (4 * Real.log 4 * (n : ℝ) / s) =
        9216 * Real.log 4 * (n : ℝ) / u := by
      rw [← huSq]
      field_simp
      norm_num
    rw [hEq, div_le_iff₀ hu]
    have hL : 18432 * Real.log 4 ≤ u := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right hL hn₀.le]
  have hπterm₂ : (2304 * u) * (2 * t^2) ≤ (n : ℝ) / 2 := by
    calc
      _ ≤ (2304 * t) * (2 * t^2) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hut (by positivity)) (by positivity)
      _ ≤ _ := by
        have h9216 : 9216 ≤ t := by linarith [show 0 ≤ (k : ℝ) by positivity]
        nlinarith only [ht4, mul_le_mul_of_nonneg_right h9216 (pow_nonneg ht.le 3)]
  have hπscaled : 2304 * u * πn ≤ (n : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hπ (show 0 ≤ 2304 * u by positivity)
    linarith only [hh, hπterm₁, hπterm₂]
  have hρu : 1 ≤ 72 * u * ρ := by
    refine (q57 hz₂ a b).trans ?_
    apply mul_le_mul_of_nonneg_right _ hρ0
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hzs) (by positivity)
  have hthird : 4 * πn ≤ ρ * (n : ℝ) / 8 := by
    apply le_of_mul_le_mul_left _ (show 0 < 576 * u by positivity)
    have hh := mul_le_mul_of_nonneg_right hρu hn₀.le
    linarith only [hπscaled, hh]
  have hρt : 1 ≤ 72 * t * ρ :=
    hρu.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hut (by positivity)) hρ0)
  have hkprod : 144 * t * ((k : ℝ) + 1) ≤ (n : ℝ) := by
    have htK : 144 * ((k : ℝ) + 1) ≤ t := by linarith
    have hKCube : 144 * ((k : ℝ) + 1) ≤ t^3 := by
      have htSquare : 1 ≤ t^2 := by linarith
      exact htK.trans (by nlinarith [mul_le_mul_of_nonneg_right htSquare ht.le])
    nlinarith only [ht4, mul_le_mul_of_nonneg_right hKCube ht.le]
  have hkρ : (k : ℝ) + 1 ≤ ρ * (n : ℝ) / 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < 144 * t by positivity)
    have hh := mul_le_mul_of_nonneg_right hρt hn₀.le
    linarith only [hkprod, hh]
  have hMain := q32 ha hb han hbn hz₂
  change ρ * ((n : ℝ) - (e + 4) * ((n : ℝ) / z) -
      (1 + e + 4 * (n.sqrt : ℝ)) * M) - 4 * πn ≤
      ((q8 a b n).card : ℝ) at hMain
  have hSig : ρ * (3 * (n : ℝ) / 4) ≤ ρ * ((n : ℝ) - (e + 4) * ((n : ℝ) / z) -
      (1 + e + 4 * (n.sqrt : ℝ)) * M) :=
    mul_le_mul_of_nonneg_left (by linarith only [hfirst, hsecond]) hρ0
  have hCard : (k : ℝ) < ((q8 a b n).card : ℝ) := by
    have hρn := mul_nonneg hρ0 hn₀.le
    linarith only [hSig, hthird, hMain, hkρ, hρn]
  exact_mod_cast hCard

theorem commonNeighbors_holds : q6 := by
  intro b k hb
  apply Filter.eventually_atTop.mp
  have h := q31 (k + 1)
  filter_upwards [h, eventually_ge_atTop b] with n hN hbN
  -- The set has more than k+1 elements, so an element lies outside [0,k].
  classical
  by_contra he
  have hn : 0 < n := hb.trans_le hbN
  have hsub : q8 n b n ⊆ Finset.range (k+1) := by
    intro x hx
    obtain ⟨hxN, ha, hb'⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_range.mpr
    exact Nat.lt_succ_of_le (by
      by_contra! hxk
      exact he ⟨x, hxk, Finset.mem_range.mp hxN, by simpa only [Adj, add_comm] using ha,
        by simpa only [Adj, add_comm] using hb'⟩)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_range] at hcard
  exact (not_lt_of_ge hcard) (hN n b hn hb le_rfl hbN)

end A256271

theorem OMA.solution : type_of% @OMA.S_oeis_a256271.main :=
  A256271.permutation_of_common_neighbors A256271.commonNeighbors_holds
