import OMAReductions.R_oeis_a283806_R1_H3_R1_H2_R1

/- Translate a private exponent in each prime-power direction. At each
level the nonzero digits require separate covering classes. This gives
the prime-factor bound for irredundant covers directly. -/

open Finset

private theorem periods (q : ℕ) (pr : q.Prime) (odd : q ≠ 2) :
    0 < orderOf (2 : ZMod q) ∧ ∀ i j : ℕ,
    2^i ≡ 2^j [MOD q] ↔ i ≡ j [MOD orderOf (2 : ZMod q)] := by
  have per := Nat.ModEq.pow_card_sub_one_eq_one pr (Nat.coprime_two_left.mpr
    (pr.odd_of_ne_two odd))
  have fp : IsOfFinOrder (2 : ZMod q) := by
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨q-1, by have := pr.one_lt; omega, ?_⟩
    simpa using (ZMod.natCast_eq_natCast_iff _ _ q).mpr per
  refine ⟨fp.orderOf_pos, ?_⟩
  intro i j
  rw [← fp.pow_eq_pow_iff_modEq, ← ZMod.natCast_eq_natCast_iff]
  simp

private theorem pick_min {n : ℕ} (S : Finset ℕ)
    (cover : ∀ i : ℕ, ∃ q ∈ S, n ≡ 2^i [MOD q]) :
    ∃ T : Finset ℕ, T ⊆ S ∧
      (∀ i : ℕ, ∃ q ∈ T, n ≡ 2^i [MOD q]) ∧
      ∀ q ∈ T, ∃ t : ℕ, n ≡ 2^t [MOD q] ∧ ∀ r ∈ T.erase q, ¬ n ≡ 2^t [MOD r] := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases smaller : ∃ q ∈ S, ∀ i : ℕ, ∃ r ∈ S.erase q, n ≡ 2^i [MOD r]
    · obtain ⟨q,hq,all⟩ := smaller
      obtain ⟨U,sub,hit,priv⟩ := ih (S.erase q) (Finset.erase_ssubset hq) all
      exact ⟨U,sub.trans (Finset.erase_subset _ _),hit,priv⟩
    push Not at smaller
    refine ⟨S, Finset.Subset.refl S, cover, ?_⟩
    intro q hq
    obtain ⟨t, avoid⟩ := smaller q hq
    obtain ⟨r, hr, hit⟩ := cover t
    have eq : r=q := by
      by_contra ne
      exact avoid r (Finset.mem_erase.mpr ⟨ne, hr⟩) hit
    exact ⟨t, eq ▸ hit, avoid⟩

private def shifts (d : ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ) :=
  d.primeFactors.sigma fun p => (Finset.range (d.factorization p)) ×ˢ Finset.Ico 1 p

private def step (M : ℕ) (x : Σ _ : ℕ, ℕ × ℕ) : ℕ :=
  x.1 ^ x.2.1 * (ordCompl[x.1] M * x.2.2)

private theorem data {d p i a : ℕ} (h : ⟨p,i,a⟩ ∈ shifts d) :
    p.Prime ∧ p^(i+1) ∣ d ∧ 0 < a ∧ a < p := by
  simp only [shifts, mem_sigma, Nat.mem_primeFactors, mem_product, mem_range, mem_Ico] at h
  exact ⟨h.1.1, (h.1.1.pow_dvd_iff_le_factorization h.1.2.2).mpr h.2.1, h.2.2⟩

private theorem misses {M d p i a : ℕ} (pos : M ≠ 0) (h : ⟨p,i,a⟩ ∈ shifts d) :
    ¬ p^(i+1) ∣ step M ⟨p,i,a⟩ := by
  obtain ⟨pr,_,lo,hi⟩ := data h
  intro dv
  change p^(i+1) ∣ p^i * (ordCompl[p] M * a) at dv
  rw [pow_succ] at dv
  have hh := Nat.dvd_of_mul_dvd_mul_left (pow_pos pr.pos i) dv
  have ha := (pr.dvd_mul.mp hh).resolve_left (Nat.not_dvd_ordCompl pr pos)
  exact hi.not_ge (Nat.le_of_dvd lo ha)

private theorem layer {M D p i a : ℕ} (pr : p.Prime) (pos : M ≠ 0) (dv : D ∣ M)
    (miss : ¬ D ∣ step M ⟨p,i,a⟩) : p^(i+1) ∣ D := by
  rw [pr.pow_dvd_iff_le_factorization (ne_zero_of_dvd_ne_zero pos dv)]
  by_contra! h
  apply miss
  calc
    D = p^(D.factorization p) * ordCompl[p] D :=
      (Nat.ordProj_mul_ordCompl_eq_self D p).symm
    _ ∣ p^i * (ordCompl[p] M * a) := Nat.mul_dvd_mul
      (pow_dvd_pow p (by omega)) (dvd_mul_of_dvd_left
        (Nat.ordCompl_dvd_ordCompl_of_dvd dv p) a)

private theorem size_le {M D d p i a r j b : ℕ} (pos : M ≠ 0)
    (dv : D ∣ M) (hx : ⟨p,i,a⟩ ∈ shifts d) (hy : ⟨r,j,b⟩ ∈ shifts d)
    (miss : ¬ D ∣ step M ⟨p,i,a⟩) (eq : step M ⟨p,i,a⟩ ≡ step M ⟨r,j,b⟩ [MOD D]) :
    p = r ∧ j ≤ i := by
  have u := layer (data hx).1 pos dv miss
  have no : ¬ p^(i+1) ∣ step M ⟨r,j,b⟩ := by
    intro hit
    exact misses pos hx (Nat.modEq_zero_iff_dvd.mp ((eq.of_dvd u).trans hit.modEq_zero_nat))
  have same : p = r := by
    by_contra ne
    have nd : ¬ r ∣ p^(i+1) := fun h =>
      ne ((Nat.prime_dvd_prime_iff_eq (data hy).1 (data hx).1).mp
        ((data hy).1.dvd_of_dvd_pow h)).symm
    exact no (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
      (Nat.dvd_ordCompl_of_dvd_not_dvd (u.trans dv) nd) b) _)
  subst r
  refine ⟨rfl, ?_⟩
  by_contra! lt
  exact no (dvd_mul_of_dvd_left (pow_dvd_pow p lt) _)

private theorem distinct {M D d : ℕ} (pos : M ≠ 0) (dv : D ∣ M)
    {x y : Σ _ : ℕ, ℕ × ℕ} (hx : x ∈ shifts d) (hy : y ∈ shifts d)
    (mx : ¬ D ∣ step M x) (my : ¬ D ∣ step M y)
    (eq : step M x ≡ step M y [MOD D]) : x = y := by
  obtain ⟨p,i,a⟩ := x
  obtain ⟨r,j,b⟩ := y
  obtain ⟨rfl, le⟩ := size_le pos dv hx hy mx eq
  have ij := le.antisymm (size_le pos dv hy hx my eq.symm).2
  subst j
  have pr := (data hx).1
  have same := eq.of_dvd (layer pr pos dv mx)
  rw [pow_succ] at same
  have ab : ordCompl[p] M * a ≡ ordCompl[p] M * b [MOD p] :=
    Nat.ModEq.mul_left_cancel' (pow_ne_zero i pr.ne_zero) same
  have h := (Nat.ModEq.cancel_left_of_coprime (Nat.coprime_ordCompl pr pos) ab).eq_of_lt_of_lt
    (data hx).2.2.2 (data hy).2.2.2
  rw [h]

theorem OMA.solution : OMA.R_oeis_a283806_R1_H3_R1_H2_R1.H1 := by
  intro n S pr cover
  obtain ⟨T,sub,all,ess⟩ := pick_min S cover
  refine ⟨T,sub,all,?_⟩
  let D := fun q : ℕ => orderOf (2 : ZMod q)
  let M := ∏ r ∈ T, D r
  have per (q : ℕ) (h : q ∈ T) := periods q (pr q (sub h)).1 (pr q (sub h)).2
  have pos : M ≠ 0 := (Finset.prod_pos (s := T) (f := D) fun q h => (per q h).1).ne'
  intro q hq
  obtain ⟨t, hit, only⟩ := ess q hq
  have select (x : Σ _ : ℕ, ℕ × ℕ) (hx : x ∈ shifts (D q)) :
      ∃ r ∈ T.erase q, n ≡ 2^(t+step M x) [MOD r] ∧ ¬ D r ∣ step M x := by
    obtain ⟨r, hr, got⟩ := all (t+step M x)
    have ne : r ≠ q := by
      rintro rfl
      have eq := ((per r hr).2 _ _).mp (got.symm.trans hit)
      have dv : D r ∣ step M x := Nat.modEq_zero_iff_dvd.mp
        (Nat.ModEq.add_left_cancel' t (by rw [add_zero]; exact eq))
      obtain ⟨p,i,a⟩ := x
      exact misses pos hx ((data hx).2.1.trans dv)
    have mem := Finset.mem_erase.mpr ⟨ne,hr⟩
    refine ⟨r,mem,got,?_⟩
    intro dv
    have eq := dv.modEq_zero_nat.add_left t
    rw [add_zero] at eq
    exact only r mem (got.trans (((per r hr).2 _ _).mpr eq))
  choose! f hf using select
  have le : (shifts (D q)).card ≤ (T.erase q).card := by
    apply Finset.card_le_card_of_injOn f (fun x hx => (hf x hx).1)
    intro x hx y hy same
    change f x = f y at same
    obtain ⟨hr,a,b⟩ := hf x hx
    have h := Finset.mem_of_mem_erase hr
    have h' := hf y hy
    rw [← same] at h'
    exact distinct pos (Finset.dvd_prod_of_mem D h) hx hy b h'.2.2
      (Nat.ModEq.add_left_cancel' t (((per _ h).2 _ _).mp (a.symm.trans h'.2.1)))
  have lt := le.trans_lt (Finset.card_erase_lt_of_mem hq)
  simpa [shifts, Finset.card_sigma, Finset.card_product, Nat.card_Ico, D] using lt
