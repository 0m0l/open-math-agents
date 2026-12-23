import OMAReductions.R_oeis_a283806_R1_H3_R1

/- A product detecting missed residue classes expands as a sum of at
most 2^k exponentials. Eliminating one frequency at a time bounds any
block of consecutive zeros unless the preceding value is also zero. -/

open Finset

private theorem backstep {ι : Type} (S : Finset ι) (z : ι → ℂ)
    (nz : ∀ a ∈ S, z a ≠ 0) (c : ι → ℂ)
    (zeros : ∀ i : ℕ, 0 < i → i ≤ S.card → ∑ a ∈ S, c a * z a ^ i = 0) :
    ∑ a ∈ S, c a * z a ^ 0 = 0 := by
  classical
  induction S using Finset.induction_on generalizing c with
  | empty => simp
  | @insert a S ha ih =>
    let b := fun i => c i * (z i - z a)
    have step (i : ℕ) :
        ∑ x ∈ S, b x * z x ^ i =
          (∑ x ∈ insert a S, c x * z x ^ (i+1)) -
            z a * (∑ x ∈ insert a S, c x * z x ^ i) := by
      have expand : ∑ x ∈ S, b x * z x ^ i = ∑ x ∈ insert a S, b x * z x ^ i := by
        rw [Finset.sum_insert ha]
        simp [b]
      rw [expand, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      dsimp [b]
      ring
    have card := Finset.card_insert_of_notMem ha
    have sub := ih (fun x hx => nz x (Finset.mem_insert_of_mem hx)) b (by
      intro i lo hi
      rw [step, zeros (i+1) (by omega) (by omega), zeros i lo (by omega), mul_zero, sub_zero])
    rw [step, zeros 1 (by decide) (by omega), zero_sub, neg_eq_zero] at sub
    exact (mul_eq_zero.mp sub).resolve_left (nz a (by simp))

private theorem miss (S : Finset ℕ) (z : ℕ → ℂ) (nz : ∀ a ∈ S, z a ≠ 0)
    (v : ℕ → ℂ) (t : ℕ) (ht : ∀ a ∈ S, z a ^ t ≠ v a) :
    ∃ i : ℕ, 0 < i ∧ i ≤ 2^S.card ∧ ∀ a ∈ S, z a ^ (t+i) ≠ v a := by
  let w := fun T : Finset ℕ => ∏ a ∈ T, z a
  let c := fun T : Finset ℕ => (∏ a ∈ T, z a ^ t) * (∏ a ∈ S \ T, -v a)
  have expand (i : ℕ) :
      (∏ a ∈ S, (z a ^ (t+i) - v a)) = ∑ T ∈ S.powerset, c T * w T ^ i := by
    simp only [pow_add, sub_eq_add_neg]
    rw [Finset.prod_add]
    apply Finset.sum_congr rfl
    intro T _
    dsimp [c, w]
    simp only [Finset.prod_mul_distrib, Finset.prod_pow]
    ring
  by_contra! no
  have vanish := backstep S.powerset w (fun T hT => Finset.prod_ne_zero_iff.mpr
    (fun a ha => nz a (Finset.mem_powerset.mp hT ha))) c (by
      intro i lo hi
      rw [Finset.card_powerset] at hi
      obtain ⟨a, ha, hit⟩ := no i lo hi
      rw [← expand]
      exact Finset.prod_eq_zero ha (sub_eq_zero.mpr hit))
  rw [← expand, Nat.add_zero] at vanish
  exact (Finset.prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr (ht a ha)) vanish

private theorem character (q : ℕ) (pr : q.Prime) (odd : q ≠ 2) :
    ∃ z : ℂ, z ≠ 0 ∧ ∀ i j : ℕ, z^i = z^j ↔ 2^i ≡ 2^j [MOD q] := by
  have per := Nat.ModEq.pow_card_sub_one_eq_one pr (Nat.coprime_two_left.mpr
    (pr.odd_of_ne_two odd))
  have fp : IsOfFinOrder (2 : ZMod q) := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨q-1, by have := pr.one_lt; omega, ?_⟩
    simpa using (ZMod.natCast_eq_natCast_iff _ _ q).mpr per
  have pos := fp.orderOf_pos
  have rt := Complex.isPrimitiveRoot_exp _ pos.ne'
  refine ⟨_, rt.ne_zero pos.ne', ?_⟩
  intro i j
  rw [(rt.isOfFinOrder pos.ne').pow_eq_pow_iff_modEq, ← rt.eq_orderOf,
    ← fp.pow_eq_pow_iff_modEq, ← ZMod.natCast_eq_natCast_iff]
  simp

private theorem pick_min {n : ℕ} (S : Finset ℕ)
    (pr : ∀ q ∈ S, q.Prime ∧ q ≠ 2)
    (cover : ∀ i : ℕ, ∃ q ∈ S, n ≡ 2^i [MOD q]) :
    ∃ T : Finset ℕ, (∀ q ∈ T, q.Prime ∧ q ≠ 2) ∧
      (∀ i : ℕ, ∃ q ∈ T, n ≡ 2^i [MOD q]) ∧
      ∀ q ∈ T, ∃ t : ℕ, n ≡ 2^t [MOD q] ∧ ∀ r ∈ T.erase q, ¬ n ≡ 2^t [MOD r] := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases smaller : ∃ q ∈ S, ∀ i : ℕ, ∃ r ∈ S.erase q, n ≡ 2^i [MOD r]
    · obtain ⟨q,hq,all⟩ := smaller
      exact ih (S.erase q) (Finset.erase_ssubset hq) (fun r hr =>
        pr r (Finset.mem_of_mem_erase hr)) all
    push Not at smaller
    refine ⟨S, pr, cover, ?_⟩
    intro q hq
    obtain ⟨t, avoid⟩ := smaller q hq
    obtain ⟨r, hr, hit⟩ := cover t
    have eq : r=q := by
      by_contra ne
      exact avoid r (Finset.mem_erase.mpr ⟨ne, hr⟩) hit
    exact ⟨t, eq ▸ hit, avoid⟩

private theorem periods {n : ℕ} (S : Finset ℕ)
    (pr : ∀ q ∈ S, q.Prime ∧ q ≠ 2)
    (cover : ∀ i : ℕ, ∃ q ∈ S, n ≡ 2^i [MOD q])
    (unique : ∀ q ∈ S, ∃ t : ℕ, n ≡ 2^t [MOD q] ∧ ∀ r ∈ S.erase q, ¬ n ≡ 2^t [MOD r]) :
    ∀ q ∈ S, q.Prime ∧ ∃ d : ℕ, 0 < d ∧ d ≤ 2^(S.card-1) ∧ q ∣ 2^d-1 := by
  have chars (q : ℕ) (hq : q ∈ S) := character q (pr q hq).1 (pr q hq).2
  choose! z hz using chars
  choose! a ha using unique
  intro q hq
  let v := fun r => z r ^ a r
  have avoid (r : ℕ) (hr : r ∈ S.erase q) : z r ^ a q ≠ v r := by
    intro eq
    have mem := Finset.mem_of_mem_erase hr
    exact (ha q hq).2 r hr ((ha r mem).1.trans (((hz r mem).2 _ _).mp eq).symm)
  obtain ⟨d, dp, db, none⟩ := miss (S.erase q) z
    (fun r hr => (hz r (Finset.mem_of_mem_erase hr)).1) v (a q) avoid
  rw [Finset.card_erase_of_mem hq] at db
  obtain ⟨r, hr, hit⟩ := cover (a q+d)
  have eq : r=q := by
    by_contra ne
    exact none r (Finset.mem_erase.mpr ⟨ne,hr⟩)
      (((hz r hr).2 _ _).mpr (hit.symm.trans (ha r hr).1))
  subst r
  have same := ((hz q hq).2 _ _).mpr (hit.symm.trans (ha q hq).1)
  rw [pow_add] at same
  have one : z q ^ d = 1 := mul_left_cancel₀ (pow_ne_zero _ (hz q hq).1)
    (by simpa using same)
  have ret := ((hz q hq).2 d 0).mp (by rwa [pow_zero])
  rw [pow_zero] at ret
  exact ⟨(pr q hq).1, d, dp, db, (Nat.modEq_iff_dvd'
    (by apply Nat.succ_le_of_lt; positivity)).mp ret.symm⟩

theorem OMA.solution : OMA.R_oeis_a283806_R1_H3_R1.H1 := by
  rintro n ⟨odd, _, S, primes, cover⟩
  let L := ∏ q ∈ S, (q-1)
  have pos : 0 < L := Finset.prod_pos fun q h => Nat.sub_pos_of_lt (primes q h).one_lt
  let T := S.erase 2
  have finite (i : ℕ) : ∃ q ∈ T, n ≡ 2^i [MOD q] := by
    let k := L*(i+1)-i
    have ge := Nat.mul_le_mul_right (i+1) pos
    have kp : 1 ≤ k := by dsimp [k]; omega
    obtain ⟨q, hq, dvd⟩ := cover k kp
    have pr := primes q hq
    have low : 1 ≤ n*2^k := by
      have : 0 < n := by obtain ⟨m, hm⟩ := odd; omega
      apply Nat.succ_le_of_lt
      positivity
    have eq := ((Nat.modEq_iff_dvd' low).mpr dvd).symm
    have neq : q ≠ 2 := by
      intro two
      rw [two] at eq
      have even : 2 ∣ n*2^k := dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
      exact (by decide : ¬ 0 ≡ 1 [MOD 2]) (even.modEq_zero_nat.symm.trans eq)
    have dv : q-1 ∣ L := Finset.dvd_prod_of_mem (fun r : ℕ => r-1) hq
    have period : 2^L ≡ 1 [MOD q] := by
      obtain ⟨m, hm⟩ := dv
      rw [hm, pow_mul]
      simpa using (Nat.ModEq.pow_card_sub_one_eq_one pr
        (Nat.coprime_two_left.mpr (pr.odd_of_ne_two neq))).pow m
    have mult := eq.mul_right (2^i)
    rw [mul_assoc, ← pow_add, show k+i=L*(i+1) by dsimp [k]; omega, pow_mul, one_mul] at mult
    have drop := (period.pow (i+1)).mul_left n
    rw [one_pow, mul_one] at drop
    exact ⟨q, Finset.mem_erase.mpr ⟨neq,hq⟩, drop.symm.trans mult⟩
  obtain ⟨U, pr, all, essential⟩ := pick_min T (fun q h =>
    ⟨primes q (Finset.mem_of_mem_erase h), (Finset.mem_erase.mp h).1⟩) finite
  exact ⟨U, periods U pr all essential, all⟩
