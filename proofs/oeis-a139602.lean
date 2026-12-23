import OMAStatements.S_oeis_a139602

open OMA.S_oeis_a139602

/-- The offsets 0, 6n, 12n have no fixed prime divisor. -/
private theorem offsets_admissible (n q : ℕ) (hq : q.Prime) :
    ∃ d : ℕ, ∀ e ∈ ({0, 6*n, 12*n} : Finset ℕ), ¬ q ∣ d+e := by
  by_cases h : q ∣ 6*n
  · refine ⟨1, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro e (rfl | rfl | rfl)
    · simpa using hq.not_dvd_one
    · exact fun hd => hq.not_dvd_one ((Nat.dvd_add_iff_left h).2 hd)
    · rw [show 12*n = 2*(6*n) by ring]
      exact fun hd => hq.not_dvd_one ((Nat.dvd_add_iff_left (dvd_mul_of_dvd_right h 2)).2 hd)
  · have avoid (i : ℕ) (hi : i ∣ 6*n) : ¬ q ∣ i*(6*n) :=
      fun hd => (hq.dvd_mul.mp hd).elim (fun hiq => h (hiq.trans hi)) h
    refine ⟨6*n, ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro e (rfl | rfl | rfl)
    · simpa using h
    · simpa [two_mul] using avoid 2 (by exact ⟨3*n, by ring⟩)
    · rw [show 6*n+12*n = 3*(6*n) by omega]
      exact avoid 3 ⟨2*n, by omega⟩

theorem OMA.solution : type_of% @OMA.S_oeis_a139602.main := by
  classical
  intro dickson n hn
  let K := Finset.Ioo 0 n
  let r (k : ℕ) := Nat.nth Nat.Prime (12*n+1+k)
  have rp (k : ℕ) : (r k).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have big (k : ℕ) : 12*n < r k :=
    (by omega : 12*n < 12*n+1+k).trans_le
      ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le _)
  have cop : Set.Pairwise (K : Set ℕ) (Function.onFun Nat.Coprime r) := by
    intro i _ j _ hij
    refine (Nat.coprime_primes (rp i) (rp j)).2 fun eq => hij ?_
    have := Nat.nth_injective Nat.infinite_setOfPred_prime eq
    omega
  let j (k : ℕ) := 6*n+6*k
  obtain ⟨b, hb⟩ := Nat.chineseRemainderOfFinset (fun k => r k - j k) r K
    (fun k _ => (rp k).ne_zero) cop
  have blocks (k : ℕ) (hk : k ∈ K) : r k ∣ b + j k := by
    have hk' : 0 < k ∧ k < n := Finset.mem_Ioo.mp hk
    have bound : j k ≤ r k := by dsimp [j]; have := big k; omega
    have eq := (hb k hk).add_right (j k)
    rw [Nat.sub_add_cancel bound] at eq
    exact Nat.modEq_zero_iff_dvd.mp (eq.trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl))
  let M := ∏ k ∈ K, r k
  have hM : 0 < M := Finset.prod_pos fun k _ => (rp k).pos
  let E : Finset ℕ := {0, 6*n, 12*n}
  let F := E.image (fun e => (M,b+e))
  have admissible (q : ℕ) (hq : q.Prime) : ∃ t : ℕ, ∀ f ∈ F, ¬ q ∣ f.1*t+f.2 := by
    by_cases hd : q ∣ M
    · obtain ⟨k,hk,hqk⟩ := (hq.prime.dvd_finsetProd_iff r).1 hd
      have eq := (Nat.prime_dvd_prime_iff_eq hq (rp k)).1 hqk
      subst q
      refine ⟨0, ?_⟩
      intro f hf
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hf
      have hkn := Finset.mem_Ioo.mp hk
      specialize big k
      simp only [Nat.mul_zero, Nat.zero_add]
      simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
      intro heq
      have hz := (Nat.modEq_zero_iff_dvd.2 (blocks k hk)).trans
        (Nat.modEq_zero_iff_dvd.2 heq).symm
      have eq : j k % r k = e % r k := Nat.ModEq.add_left_cancel' b hz
      rw [Nat.mod_eq_of_lt (by dsimp [j]; omega), Nat.mod_eq_of_lt (by omega)] at eq
      dsimp [j] at eq
      omega
    · obtain ⟨d,hdgood⟩ := offsets_admissible n q hq
      let _ : Fact q.Prime := ⟨hq⟩
      have hM' : (M : ZMod q) ≠ 0 := fun h => hd ((ZMod.natCast_eq_zero_iff _ _).1 h)
      let z : ZMod q := ((d : ZMod q) - b) / M
      refine ⟨z.val, ?_⟩
      intro f hf
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hf
      intro h
      apply hdgood e he
      apply (ZMod.natCast_eq_zero_iff _ _).1
      have hz : (M : ZMod q)*z + b = d := by dsimp [z]; field_simp; ring
      have van := (ZMod.natCast_eq_zero_iff _ _).2 h
      change ((M * z.val + (b+e) : ℕ) : ZMod q) = 0 at van
      push_cast at van ⊢
      rwa [ZMod.natCast_zmod_val, ← add_assoc, hz] at van
  obtain ⟨t,ht,primes⟩ := dickson F (by rintro f hf; obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hf; exact hM)
    admissible M
  have pr (e : ℕ) (he : e ∈ E) : (M*t+(b+e)).Prime :=
    primes _ (Finset.mem_image_of_mem _ he)
  let u := M*t+b
  have valid : u+6*n ∈ centers n := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [u, Nat.add_assoc] using pr (6*n) (by simp [E])
    · simpa [u] using pr 0 (by simp [E])
    · simpa [u, show 12*n = 6*n+6*n by omega, Nat.add_assoc] using pr (12*n) (by simp [E])
    · intro k hk hkn pair
      have hk' := Finset.mem_Ioo.mpr ⟨hk,hkn⟩
      have hdiv : r k ∣ M := Finset.dvd_prod_of_mem r hk'
      have dvd : r k ∣ u+6*n+6*k := by
        rw [show u+6*n+6*k = M*t+(b+j k) by dsimp [u,j]; omega]
        exact dvd_add (dvd_mul_of_dvd_left hdiv t) (blocks k hk')
      have hrM := Nat.le_of_dvd hM hdiv
      have ht' := Nat.le_mul_of_pos_left t hM
      have := (Nat.prime_dvd_prime_iff_eq (rp k) pair.2).1 dvd
      dsimp [u] at this
      omega
  let ex : ∃ p, p ∈ centers n := ⟨_, valid⟩
  exact ⟨Nat.find ex, Nat.find_spec ex, fun _ => Nat.find_le⟩
