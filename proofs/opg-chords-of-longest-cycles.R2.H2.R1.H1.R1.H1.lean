-- Credit: @longvvy
import OMAReductions.R_opg_chords_of_longest_cycles_R2_H2_R1_H1_R1

open scoped BigOperators
open SimpleGraph Finset

namespace OMA.P_opg_chords_H1

/-! ### Part 1: Finite-difference Combinatorial Nullstellensatz for `Fin n → Fin 3` -/

private def fdWeight : Fin 3 → ℤ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => -2
  | ⟨2, _⟩ => 1

private def fdOneD (k : ℕ) : ℤ :=
  ∑ r : Fin 3, fdWeight r * ((r : ℕ) : ℤ) ^ k

private lemma fdOneD_zero : fdOneD 0 = 0 := by decide
private lemma fdOneD_one : fdOneD 1 = 0 := by decide
private lemma fdOneD_two : fdOneD 2 = 2 := by decide

private lemma fd_monomial {n : ℕ} (e : Fin n → ℕ) (hsum : ∑ v : Fin n, e v = 2 * n) :
    (∑ c : Fin n → Fin 3,
      (∏ v : Fin n, fdWeight (c v)) * ∏ v : Fin n, ((c v : ℕ) : ℤ) ^ e v) =
    if (∀ v : Fin n, e v = 2) then (2 : ℤ) ^ n else 0 := by
  have hfactor :
      (∑ c : Fin n → Fin 3,
        (∏ v : Fin n, fdWeight (c v)) * ∏ v : Fin n, ((c v : ℕ) : ℤ) ^ e v) =
      ∏ v : Fin n, fdOneD (e v) := by
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum (fun v (r : Fin 3) => fdWeight r * ((r : ℕ) : ℤ) ^ e v)).symm
  rw [hfactor]
  by_cases hall : ∀ v : Fin n, e v = 2
  · rw [if_pos hall]
    simp [hall, fdOneD_two]
  · rw [if_neg hall]
    have hex : ∃ v : Fin n, e v < 2 := by
      by_contra hge
      push Not at hge
      apply hall
      by_contra hne
      push Not at hne
      obtain ⟨v₀, hv₀⟩ := hne
      have hgt : 2 < e v₀ := lt_of_le_of_ne (hge v₀) (Ne.symm hv₀)
      have hlt : ∑ v : Fin n, 2 < ∑ v : Fin n, e v :=
        Finset.sum_lt_sum (fun v _ => hge v) ⟨v₀, Finset.mem_univ v₀, hgt⟩
      simp at hlt
      omega
    obtain ⟨v₀, hv₀⟩ := hex
    apply Finset.prod_eq_zero (Finset.mem_univ v₀)
    interval_cases h : e v₀
    · exact fdOneD_zero
    · exact fdOneD_one

/-! ### Part 2: 6-regular multigraphs have `4 ∣ #EO` -/

private lemma card_even_of_fixedPointFree_invol {α : Type*} [DecidableEq α] (S : Finset α)
    (f : α → α) (hmem : ∀ x ∈ S, f x ∈ S) (hinv : ∀ x ∈ S, f (f x) = x)
    (hne : ∀ x ∈ S, f x ≠ x) : Even S.card := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hneS : S.Nonempty
    · obtain ⟨x, hx⟩ := hneS
      have hfx : f x ∈ S := hmem x hx
      have hne_x : f x ≠ x := hne x hx
      let S' := (S.erase x).erase (f x)
      have hsub : S'.card + 2 = S.card := by
        have hfx' : f x ∈ S.erase x := Finset.mem_erase.mpr ⟨hne_x, hfx⟩
        have h1 : S'.card + 1 = (S.erase x).card := Finset.card_erase_add_one hfx'
        have h2 : (S.erase x).card + 1 = S.card := Finset.card_erase_add_one hx
        omega
      have hS' : Even S'.card := by
        apply ih S'.card (by omega) S'
        · intro y hy
          simp only [S', Finset.mem_erase] at hy ⊢
          refine ⟨?_, ?_, hmem y hy.2.2⟩
          · intro h; apply hy.2.1; have := congrArg f h; rwa [hinv y hy.2.2, hinv x hx] at this
          · intro h; apply hy.1; have := congrArg f h; rwa [hinv y hy.2.2] at this
        · intro y hy; exact hinv y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
        · intro y hy; exact hne y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hy))
        · rfl
      obtain ⟨k, hk⟩ := hS'
      exact ⟨k + 1, by omega⟩
    · rw [← hcard, Finset.not_nonempty_iff_eq_empty.mp hneS, Finset.card_empty]
      exact ⟨0, rfl⟩

private def mTail {V E : Type*} (u v : E → V) (O : E → Bool) (e : E) : V :=
  if O e then v e else u e

private def mOutDeg {V E : Type*} [Fintype E] [DecidableEq V]
    (u v : E → V) (O : E → Bool) (x : V) : ℕ :=
  (Finset.univ.filter fun e : E => mTail u v O e = x).card

private def mCount {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (u v : E → V) (a : V → ℕ) : ℕ :=
  (Finset.univ.filter fun O : E → Bool => ∀ x : V, mOutDeg u v O x = a x).card

private lemma even_mCount_of_all_odd {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] [Nonempty V]
    (u v : E → V) (a : V → ℕ) (hodd : ∀ x : V, Odd (a x)) :
    Even (mCount u v a) := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty V›
  let c : V → ℕ := Function.update a x₀ (a x₀ - 1)
  let P : Finset ((E → Bool) × E) :=
    Finset.univ.filter fun p =>
      ∀ x : V, mOutDeg u v p.1 x = c x + if mTail u v p.1 p.2 = x then 1 else 0
  -- Fixed-point-free involution on P: flip bit at edge p.2
  have hP_even : Even P.card := by
    let fl : (E → Bool) × E → (E → Bool) × E := fun p => (Function.update p.1 p.2 (!p.1 p.2), p.2)
    apply card_even_of_fixedPointFree_invol P fl
    · intro p hp
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      intro x
      have h1 := hp x
      -- Out-degree on E \ {p.2} is unchanged when updating p.1 at p.2
      have hrest : ∀ O : E → Bool,
          mOutDeg u v O x =
            ((Finset.univ.erase p.2).filter fun e => mTail u v O e = x).card +
            if mTail u v O p.2 = x then 1 else 0 := by
        intro O
        unfold mOutDeg
        have hsplit : Finset.univ.filter (fun e => mTail u v O e = x) =
            (Finset.univ.erase p.2).filter (fun e => mTail u v O e = x) ∪
            if mTail u v O p.2 = x then {p.2} else ∅ := by
          ext e
          by_cases he : e = p.2
          · subst he; by_cases ht : mTail u v O p.2 = x <;> simp [ht]
          · by_cases ht : mTail u v O p.2 = x <;> simp [he, ht]
        rw [hsplit, Finset.card_union_of_disjoint]
        · by_cases ht : mTail u v O p.2 = x <;> simp [ht]
        · by_cases ht : mTail u v O p.2 = x <;> simp [ht]
      have hsame :
          ((Finset.univ.erase p.2).filter fun e => mTail u v (Function.update p.1 p.2 (!p.1 p.2)) e = x) =
          ((Finset.univ.erase p.2).filter fun e => mTail u v p.1 e = x) := by
        refine Finset.filter_congr fun e he => ?_
        have hne : e ≠ p.2 := (Finset.mem_erase.mp he).1
        simp [mTail, Function.update_of_ne hne]
      have h2 := hrest p.1
      have h3 := hrest (Function.update p.1 p.2 (!p.1 p.2))
      rw [hsame] at h3
      simp only [fl]
      omega
    · intro p _
      rcases p with ⟨O, e₀⟩
      dsimp only [fl]
      refine Prod.ext ?_ rfl
      funext e
      by_cases he : e = e₀
      · subst he; simp
      · simp [Function.update_of_ne he]
    · intro p _ h
      have h1 := congrFun (congrArg Prod.fst h) p.2
      simp [fl] at h1
  -- Group P by x = mTail u v p.1 p.2
  have hP_sum : P.card =
      ∑ x : V, (c x + 1) * mCount u v (fun y => c y + if x = y then 1 else 0) := by
    have h1 : P.card = ∑ x : V, (P.filter fun p => mTail u v p.1 p.2 = x).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext p; simp
      · intro x _ y _ hxy
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        exact hxy ((Finset.mem_filter.mp hp1).2.symm.trans (Finset.mem_filter.mp hp2).2)
    rw [h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    let Sx := Finset.univ.filter fun O : E → Bool =>
      ∀ y : V, mOutDeg u v O y = c y + if x = y then 1 else 0
    have hfib : (P.filter fun p => mTail u v p.1 p.2 = x).card =
        ∑ O ∈ Sx, (Finset.univ.filter fun e : E => mTail u v O e = x).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => ⟨p.1, p.2⟩) ?_ ?_ ?_
      · intro p hp
        simp only [P, Sx, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sigma] at hp ⊢
        refine ⟨fun y => ?_, hp.2⟩
        have hy := hp.1 y
        rw [hp.2] at hy
        exact hy
      · intro p₁ _ p₂ _ h
        rcases p₁ with ⟨o1, e1⟩
        rcases p₂ with ⟨o2, e2⟩
        simp only [Sigma.mk.injEq, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
      · rintro ⟨O, e⟩ hmem
        simp only [Sx, Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        refine ⟨(O, e), ?_, rfl⟩
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun y => by rw [hmem.2]; exact hmem.1 y, hmem.2⟩
    rw [hfib]
    have hconst : ∀ O ∈ Sx, (Finset.univ.filter fun e : E => mTail u v O e = x).card = c x + 1 := by
      intro O hO
      have := (Finset.mem_filter.mp hO).2 x
      simpa [mOutDeg] using this
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, mul_comm]
    simp [mCount, Sx]
  -- Reduce hP_sum mod 2
  have hmod : P.card % 2 = mCount u v a % 2 := by
    rw [hP_sum]
    have hsplit : (∑ x : V, (c x + 1) * mCount u v (fun y => c y + if x = y then 1 else 0)) =
        (c x₀ + 1) * mCount u v (fun y => c y + if x₀ = y then 1 else 0) +
        ∑ x ∈ Finset.univ.erase x₀,
          (c x + 1) * mCount u v (fun y => c y + if x = y then 1 else 0) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ x₀)).symm
    rw [hsplit]
    have hrest_even : Even (∑ x ∈ Finset.univ.erase x₀,
        (c x + 1) * mCount u v (fun y => c y + if x = y then 1 else 0)) := by
      apply Finset.even_sum
      intro x hx
      have hne : x ≠ x₀ := (Finset.mem_erase.mp hx).1
      have hcx : c x = a x := Function.update_of_ne hne _ _
      obtain ⟨k, hk⟩ := hodd x
      exact Even.mul_right ⟨k + 1, by omega⟩ _
    have hx0_eq : (fun y => c y + if x₀ = y then 1 else 0) = a := by
      funext y
      by_cases hy : y = x₀
      · subst hy
        obtain ⟨k, hk⟩ := hodd y
        simp [c, Function.update_self]; omega
      · simp [c, Function.update_of_ne hy, Ne.symm hy]
    have hcx0 : c x₀ + 1 = a x₀ := by
      obtain ⟨k, hk⟩ := hodd x₀
      simp [c, Function.update_self]; omega
    rw [hx0_eq, hcx0]
    obtain ⟨k, hk⟩ := hodd x₀
    obtain ⟨r, hr⟩ := hrest_even
    rw [hk, hr]
    have heq : (2 * k + 1) * mCount u v a + (r + r) =
        mCount u v a + 2 * (k * mCount u v a + r) := by ring
    rw [heq]
    omega
  obtain ⟨r, hr⟩ := hP_even
  rw [Nat.even_iff]
  omega

private lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma four_dvd_mCount_three {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E]
    (u v : E → V) (hk : 1 ≤ Fintype.card V)
    (hdeg : ∀ x : V,
      (Finset.univ.filter fun e : E => u e = x).card +
      (Finset.univ.filter fun e : E => v e = x).card = 6) :
    4 ∣ mCount u v (fun _ => 3) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let OddO : Finset (E → Bool) := Finset.univ.filter fun O => ∀ x : V, Odd (mOutDeg u v O x)
  have hEcard : Fintype.card E = 3 * Fintype.card V := by
    have h1 : ∑ x : V, (Finset.univ.filter fun e : E => u e = x).card = Fintype.card E := by
      simpa using (Finset.card_eq_sum_card_fiberwise
        (f := u) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
    have h2 : ∑ x : V, (Finset.univ.filter fun e : E => v e = x).card = Fintype.card E := by
      simpa using (Finset.card_eq_sum_card_fiberwise
        (f := v) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)).symm
    have hsum : ∑ x : V, ((Finset.univ.filter fun e : E => u e = x).card +
        (Finset.univ.filter fun e : E => v e = x).card) = 6 * Fintype.card V := by
      simp [hdeg]; ring
    rw [Finset.sum_add_distrib, h1, h2] at hsum
    omega
  -- Step 1: 4 ∣ OddO.card
  have hOdd_dvd : 4 ∣ OddO.card := by
    by_cases hne : OddO.Nonempty
    · obtain ⟨O₀, hO₀⟩ := hne
      simp only [OddO, Finset.mem_filter, Finset.mem_univ, true_and] at hO₀
      -- Incidence linear map incMap : (E → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2)
      let incMap : (E → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) :=
        { toFun := fun f x =>
            (∑ e : E, if u e = x then f e else 0) + (∑ e : E, if v e = x then f e else 0)
          map_add' := fun f g => by
            funext x
            simp only [Pi.add_apply]
            have h1 : ∀ w : E → V, (∑ e : E, if w e = x then f e + g e else 0) =
                (∑ e : E, if w e = x then f e else 0) + (∑ e : E, if w e = x then g e else 0) := by
              intro w
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun e _ => ?_
              split_ifs <;> simp
            rw [h1 u, h1 v]; ring
          map_smul' := fun r f => by
            funext x
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            have h1 : ∀ w : E → V, (∑ e : E, if w e = x then r * f e else 0) =
                r * (∑ e : E, if w e = x then f e else 0) := by
              intro w
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun e _ => ?_
              split_ifs <;> simp
            rw [h1 u, h1 v]; ring }
      -- Bijection between OddO and ker incMap
      have hcard_ker : OddO.card = Fintype.card (LinearMap.ker incMap) := by
        rw [← Finset.card_univ]
        refine Finset.card_bij
          (fun O hO => ⟨fun e => if O e ≠ O₀ e then (1 : ZMod 2) else 0, ?_⟩)
          (fun _ _ => Finset.mem_univ _) ?_ ?_
        · simp only [OddO, Finset.mem_filter, Finset.mem_univ, true_and] at hO
          rw [LinearMap.mem_ker]
          funext x
          have hmod2 : ∀ O : E → Bool,
              ((mOutDeg u v O x : ℕ) : ZMod 2) =
              ∑ e : E, if mTail u v O e = x then (1 : ZMod 2) else 0 := by
            intro O; simp [mOutDeg]
          have hdiff : ∀ e : E,
              ((if mTail u v O e = x then (1 : ZMod 2) else 0) +
               (if mTail u v O₀ e = x then (1 : ZMod 2) else 0)) =
              (if u e = x then (if O e ≠ O₀ e then (1 : ZMod 2) else 0) else 0) +
              (if v e = x then (if O e ≠ O₀ e then (1 : ZMod 2) else 0) else 0) := by
            intro e
            simp only [mTail]
            rcases Bool.eq_false_or_eq_true (O e) with hOe | hOe <;>
              rcases Bool.eq_false_or_eq_true (O₀ e) with hO0e | hO0e <;>
              by_cases hu : u e = x <;> by_cases hv : v e = x <;>
              simp [hOe, hO0e, hu, hv] <;> decide
          have hsum_eq :
              incMap (fun e => if O e ≠ O₀ e then (1 : ZMod 2) else 0) x =
              ((mOutDeg u v O x : ℕ) : ZMod 2) + ((mOutDeg u v O₀ x : ℕ) : ZMod 2) := by
            rw [hmod2 O, hmod2 O₀, ← Finset.sum_add_distrib]
            change (∑ e : E, if u e = x then (if O e ≠ O₀ e then (1 : ZMod 2) else 0) else 0) +
                (∑ e : E, if v e = x then (if O e ≠ O₀ e then (1 : ZMod 2) else 0) else 0) = _
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun e _ => (hdiff e).symm
          rw [hsum_eq]
          obtain ⟨k1, hk1⟩ := hO x
          obtain ⟨k2, hk2⟩ := hO₀ x
          rw [hk1, hk2]
          push_cast
          have h2 : (2 : ZMod 2) = 0 := by decide
          simp [h2]
          exact (by decide : (1 : ZMod 2) + 1 = 0)
        · intro O₁ _ O₂ _ heq
          have hfn := congrArg Subtype.val heq
          funext e
          have he := congrFun hfn e
          cases h1 : O₁ e <;> cases h2 : O₂ e <;> cases h0 : O₀ e <;>
            simp [h1, h2, h0] at he ⊢
        · rintro ⟨f, hf⟩ _
          let O : E → Bool := fun e => if f e = 1 then !O₀ e else O₀ e
          have hf_eq : (fun e => if O e ≠ O₀ e then (1 : ZMod 2) else 0) = f := by
            funext e
            have hfe : f e = 0 ∨ f e = 1 := zmod2_cases (f e)
            rcases hfe with h0 | h1
            · simp [O, h0]
            · simp [O, h1]
          refine ⟨O, ?_, Subtype.ext hf_eq⟩
          simp only [OddO, Finset.mem_filter, Finset.mem_univ, true_and]
          intro x
          have hfx := congrFun (LinearMap.mem_ker.mp hf) x
          rw [← hf_eq] at hfx
          have hmod2 : ∀ O' : E → Bool,
              ((mOutDeg u v O' x : ℕ) : ZMod 2) =
              ∑ e : E, if mTail u v O' e = x then (1 : ZMod 2) else 0 := by
            intro O'; simp [mOutDeg]
          have hdiff : ∀ e : E,
              ((if mTail u v O e = x then (1 : ZMod 2) else 0) +
               (if mTail u v O₀ e = x then (1 : ZMod 2) else 0)) =
              (if u e = x then (if O e ≠ O₀ e then (1 : ZMod 2) else 0) else 0) +
              (if v e = x then (if O e ≠ O₀ e then (1 : ZMod 2) else 0) else 0) := by
            intro e
            simp only [mTail]
            rcases Bool.eq_false_or_eq_true (O e) with hOe | hOe <;>
              rcases Bool.eq_false_or_eq_true (O₀ e) with hO0e | hO0e <;>
              by_cases hu : u e = x <;> by_cases hv : v e = x <;>
              simp [hOe, hO0e, hu, hv] <;> decide
          have hsum_eq :
              ((mOutDeg u v O x : ℕ) : ZMod 2) + ((mOutDeg u v O₀ x : ℕ) : ZMod 2) = 0 := by
            rw [hmod2 O, hmod2 O₀, ← Finset.sum_add_distrib]
            have hstep : (∑ e : E, ((if mTail u v O e = x then (1 : ZMod 2) else 0) +
                (if mTail u v O₀ e = x then (1 : ZMod 2) else 0))) =
                incMap (fun e => if O e ≠ O₀ e then (1 : ZMod 2) else 0) x := by
              have h1 := Finset.sum_congr rfl fun e (_ : e ∈ Finset.univ) => hdiff e
              rw [h1, Finset.sum_add_distrib]
              rfl
            rw [hstep, hfx]
            rfl
          have hO0_z : ((mOutDeg u v O₀ x : ℕ) : ZMod 2) = 1 := by
            obtain ⟨k, hk⟩ := hO₀ x
            rw [hk]; push_cast
            have h2 : (2 : ZMod 2) = 0 := by decide
            simp [h2]
          rw [hO0_z] at hsum_eq
          have hO_z : ((mOutDeg u v O x : ℕ) : ZMod 2) = 1 := by
            rcases zmod2_cases ((mOutDeg u v O x : ℕ) : ZMod 2) with h0 | h1
            · rw [h0, zero_add] at hsum_eq; exact absurd hsum_eq (by decide)
            · exact h1
          rw [Nat.odd_iff]
          by_contra hev
          have h0 : mOutDeg u v O x % 2 = 0 := by omega
          have hdiv : 2 ∣ mOutDeg u v O x := Nat.dvd_of_mod_eq_zero h0
          obtain ⟨k, hk⟩ := hdiv
          rw [hk] at hO_z
          push_cast at hO_z
          have h2 : (2 : ZMod 2) = 0 := by decide
          simp [h2] at hO_z
      -- Bound finrank (ker incMap) ≥ 2 via range incMap ≤ ker sumMap
      let sumMap : (V → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun g => ∑ x : V, g x
          map_add' := fun g₁ g₂ => by simp [Finset.sum_add_distrib]
          map_smul' := fun r g => by simp [Finset.mul_sum] }
      have hrange_le : LinearMap.range incMap ≤ LinearMap.ker sumMap := by
        rintro _ ⟨f, rfl⟩
        rw [LinearMap.mem_ker]
        change ∑ x : V, ((∑ e : E, if u e = x then f e else 0) +
            (∑ e : E, if v e = x then f e else 0)) = 0
        have hswap : ∀ w : E → V, (∑ x : V, ∑ e : E, if w e = x then f e else 0) = ∑ e : E, f e := by
          intro w; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e _ => by simp
        rw [Finset.sum_add_distrib, hswap u, hswap v, ← two_mul]
        have h2 : (2 : ZMod 2) = 0 := by decide
        rw [h2, zero_mul]
      have hsurj : LinearMap.range sumMap = ⊤ := by
        rw [Submodule.eq_top_iff']
        intro r
        obtain ⟨x₀⟩ := ‹Nonempty V›
        refine ⟨fun x => if x = x₀ then r else 0, ?_⟩
        change ∑ x : V, (if x = x₀ then r else 0) = r
        simp
      have hker_sum : Module.finrank (ZMod 2) (LinearMap.ker sumMap) + 1 = Fintype.card V := by
        have h := LinearMap.finrank_range_add_finrank_ker sumMap
        rw [hsurj, finrank_top, Module.finrank_self, Module.finrank_pi] at h
        omega
      have hrange_le_rk : Module.finrank (ZMod 2) (LinearMap.range incMap) ≤ Fintype.card V - 1 := by
        have := Submodule.finrank_mono hrange_le
        omega
      have hrk_ker : 2 ≤ Module.finrank (ZMod 2) (LinearMap.ker incMap) := by
        have h := LinearMap.finrank_range_add_finrank_ker incMap
        rw [Module.finrank_pi] at h
        omega
      have hcard_pow : Fintype.card (LinearMap.ker incMap) =
          2 ^ Module.finrank (ZMod 2) (LinearMap.ker incMap) := by
        simpa [ZMod.card] using Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker incMap)
      rw [hcard_ker, hcard_pow]
      have : 4 = 2 ^ 2 := by decide
      rw [this]
      exact Nat.pow_dvd_pow 2 hrk_ker
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      exact dvd_zero 4
  -- Step 2: Partition OddO by out-degree sequence a : V → Fin 7
  have hle6 : ∀ (O : E → Bool) (x : V), mOutDeg u v O x ≤ 6 := by
    intro O x
    have hsub : (Finset.univ.filter fun e : E => mTail u v O e = x) ⊆
        (Finset.univ.filter fun e : E => u e = x) ∪ (Finset.univ.filter fun e : E => v e = x) := by
      intro e he
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
      simp only [mTail] at he
      rcases Bool.eq_false_or_eq_true (O e) with h | h <;> simp [h] at he <;> simp [he]
    have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hd := hdeg x
    unfold mOutDeg; omega
  have hrev_deg : ∀ (O : E → Bool) (x : V),
      mOutDeg u v O x + mOutDeg u v (fun e => !O e) x = 6 := by
    intro O x
    have hsplit : ∀ e : E,
        (if mTail u v O e = x then 1 else 0) + (if mTail u v (fun e => !O e) e = x then 1 else 0) =
        (if u e = x then 1 else 0) + (if v e = x then 1 else 0) := by
      intro e; simp only [mTail]
      rcases Bool.eq_false_or_eq_true (O e) with hOe | hOe <;>
        by_cases hu : u e = x <;> by_cases hv : v e = x <;> simp [hOe, hu, hv]
    have hsum : (∑ e : E, ((if mTail u v O e = x then 1 else 0) +
        (if mTail u v (fun e => !O e) e = x then 1 else 0))) =
        ∑ e : E, ((if u e = x then 1 else 0) + (if v e = x then 1 else 0)) :=
      Finset.sum_congr rfl fun e _ => hsplit e
    simp only [Finset.sum_add_distrib, ← Finset.card_filter] at hsum
    have hd := hdeg x
    unfold mOutDeg; omega
  let A : Finset (V → Fin 7) := Finset.univ.filter fun a => ∀ x : V, Odd (a x).val
  let a3 : V → Fin 7 := fun _ => ⟨3, by decide⟩
  have ha3 : a3 ∈ A := by
    simp only [A, a3, Finset.mem_filter, Finset.mem_univ, true_and]
    intro _; exact ⟨1, rfl⟩
  have hOdd_sum : OddO.card = ∑ a ∈ A, mCount u v (fun x => (a x).val) := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := fun O : E → Bool => fun x : V => (⟨mOutDeg u v O x, by have := hle6 O x; omega⟩ : Fin 7))
      (s := OddO) (t := A) (fun O hO => by
        have hO' : O ∈ OddO := hO
        simp only [OddO, A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hO' ⊢
        exact fun x => hO' x)
    rw [h]
    refine Finset.sum_congr rfl fun a ha => ?_
    congr 1
    ext O
    simp only [OddO, A, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    constructor
    · rintro ⟨_, hEq⟩ x
      exact congrArg Fin.val (congrFun hEq x)
    · intro hEq
      refine ⟨fun x => by rw [hEq x]; exact ha x, ?_⟩
      funext x; exact Fin.ext (hEq x)
  have hnon_euler : 4 ∣ ∑ a ∈ A.erase a3, mCount u v (fun x => (a x).val) := by
    -- Pair each a ∈ A.erase a3 with rev a := fun x => 6 - a x
    let rev : (V → Fin 7) → (V → Fin 7) := fun a x => ⟨6 - (a x).val, by omega⟩
    have hrev_mem : ∀ a ∈ A.erase a3, rev a ∈ A.erase a3 := by
      intro a ha
      simp only [A, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      refine ⟨?_, fun x => ?_⟩
      · intro h; apply ha.1; funext x
        have hlt := (a x).isLt
        have hx := congrArg Fin.val (congrFun h x)
        simp only [rev, a3] at hx
        exact Fin.ext (by change (a x).val = 3; omega)
      · have hlt := (a x).isLt
        obtain ⟨k, hk⟩ := ha.2 x
        exact ⟨2 - k, by change 6 - (a x).val = _; omega⟩
    have hrev_inv : ∀ a ∈ A.erase a3, rev (rev a) = a := by
      intro a _; funext x; ext; change 6 - (6 - (a x).val) = (a x).val; omega
    have hrev_ne : ∀ a ∈ A.erase a3, rev a ≠ a := by
      intro a ha h
      apply (Finset.mem_erase.mp ha).1
      funext x
      have hx := congrArg Fin.val (congrFun h x)
      simp only [rev] at hx
      exact Fin.ext (by change (a x).val = 3; omega)
    have hrev_cnt : ∀ a ∈ A.erase a3,
        mCount u v (fun x => (rev a x).val) = mCount u v (fun x => (a x).val) := by
      intro a _
      refine Finset.card_bij (fun O _ => fun e => !O e) ?_ ?_ ?_
      · intro O hO
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hO ⊢
        intro x
        have h1 := hO x
        have h2 := hrev_deg O x
        change mOutDeg u v (fun e => !O e) x = (a x).val
        simp only [rev] at h1
        omega
      · intro O₁ _ O₂ _ h
        funext e
        have := congrFun h e
        cases h1 : O₁ e <;> cases h2 : O₂ e <;> simp_all
      · intro O hO
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hO
        refine ⟨fun e => !O e, ?_, by funext e; simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro x
        have h1 := hO x
        have h2 := hrev_deg O x
        change mOutDeg u v (fun e => !O e) x = 6 - (a x).val
        omega
    -- Every term in the sum is even by Louvre Lemma, and pairing with rev gives another factor of 2!
    have h2sum : ∀ S : Finset (V → Fin 7),
        (∀ a ∈ S, rev a ∈ S) → (∀ a ∈ S, rev a ≠ a) →
        (∀ a ∈ S, Even (mCount u v (fun x => (a x).val))) →
        (∀ a ∈ S, mCount u v (fun x => (rev a x).val) = mCount u v (fun x => (a x).val)) →
        4 ∣ ∑ a ∈ S, mCount u v (fun x => (a x).val) := by
      intro S
      induction hcard : S.card using Nat.strong_induction_on generalizing S with
      | h n ih =>
        intro hmem hne hev hcnt
        by_cases hS : S.Nonempty
        · obtain ⟨a, ha⟩ := hS
          let S' := (S.erase a).erase (rev a)
          have hra : rev a ∈ S := hmem a ha
          have hnea : rev a ≠ a := hne a ha
          have hsub : S'.card < n := by
            have h1 : S'.card + 1 = (S.erase a).card :=
              Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hnea, hra⟩)
            have h2 : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one ha
            omega
          have hsum_split : (∑ x ∈ S, mCount u v (fun y => (x y).val)) =
              mCount u v (fun y => (a y).val) + mCount u v (fun y => (rev a y).val) +
              ∑ x ∈ S', mCount u v (fun y => (x y).val) := by
            rw [← Finset.add_sum_erase _ _ ha,
              ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hnea, hra⟩)]
            ring
          rw [hsum_split, hcnt a ha]
          obtain ⟨k, hk⟩ := hev a ha
          have hpair : 4 ∣ mCount u v (fun y => (a y).val) + mCount u v (fun y => (a y).val) := by
            exact ⟨k, by omega⟩
          have hrest : 4 ∣ ∑ x ∈ S', mCount u v (fun y => (x y).val) := by
            refine ih S'.card hsub S' rfl ?_ ?_ ?_ ?_
            · intro x hx
              simp only [S', Finset.mem_erase] at hx ⊢
              refine ⟨?_, ?_, hmem x hx.2.2⟩
              · intro h; apply hx.2.1; funext z
                have hlt1 := (x z).isLt; have hlt2 := (a z).isLt
                have := congrArg (fun g => (g z).val) h
                simp only [rev] at this; exact Fin.ext (by omega)
              · intro h; apply hx.1; funext z
                have hlt1 := (x z).isLt; have hlt2 := (a z).isLt
                have := congrArg (fun g => (g z).val) h
                simp only [rev] at this
                exact Fin.ext (by change (x z).val = 6 - (a z).val; omega)
            · intro x hx; exact hne x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
            · intro x hx; exact hev x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
            · intro x hx; exact hcnt x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx))
          exact dvd_add hpair hrest
        · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.sum_empty]
          exact dvd_zero 4
    apply h2sum (A.erase a3) hrev_mem hrev_ne _ hrev_cnt
    intro a ha
    exact even_mCount_of_all_odd u v _ (Finset.mem_filter.mp (Finset.mem_of_mem_erase ha)).2
  rw [← Finset.add_sum_erase _ _ ha3] at hOdd_sum
  have h4 : 4 ∣ mCount u v (fun x => (a3 x).val) +
      ∑ a ∈ A.erase a3, mCount u v (fun x => (a x).val) := hOdd_sum ▸ hOdd_dvd
  exact (Nat.dvd_add_left hnon_euler).mp h4

/-! ### Part 3: Cycle-plus-triangles graph `D` has `#EO(D) ≡ 2 (mod 4)` and a proper 3-coloring -/

private def nextFin {n : ℕ} (hn : 0 < n) (k : Fin n) : Fin n :=
  ⟨(k.val + 1) % n, Nat.mod_lt _ hn⟩

private def prevFin {n : ℕ} (hn : 0 < n) (k : Fin n) : Fin n :=
  ⟨(k.val + n - 1) % n, Nat.mod_lt _ hn⟩

private lemma prevFin_nextFin {n : ℕ} (hn : 0 < n) (k : Fin n) :
    prevFin hn (nextFin hn k) = k := by
  ext
  simp only [prevFin, nextFin]
  by_cases h : k.val + 1 < n
  · rw [Nat.mod_eq_of_lt h]
    have : k.val + 1 + n - 1 = k.val + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
  · have hk : k.val + 1 = n := by omega
    rw [hk, Nat.mod_self]
    have : 0 + n - 1 = k.val := by omega
    rw [this, Nat.mod_eq_of_lt k.isLt]

private lemma nextFin_prevFin {n : ℕ} (hn : 0 < n) (k : Fin n) :
    nextFin hn (prevFin hn k) = k := by
  ext
  simp only [prevFin, nextFin]
  have hklt := k.isLt
  by_cases h : k.val = 0
  · have h1 : k.val + n - 1 = n - 1 := by omega
    have h2 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2, show n - 1 + 1 = n by omega, Nat.mod_self, h]
  · have h1 : k.val + n - 1 = (k.val - 1) + n := by omega
    have h2 : (k.val - 1) % n = k.val - 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, Nat.add_mod_right, h2, show k.val - 1 + 1 = k.val by omega, Nat.mod_eq_of_lt hklt]

private def triEquiv (m : ℕ) : Fin m × Fin 3 ≃ Fin (3 * m) where
  toFun p := ⟨3 * p.1.val + p.2.val, by omega⟩
  invFun k := (⟨k.val / 3, by omega⟩, ⟨k.val % 3, Nat.mod_lt _ (by decide)⟩)
  left_inv p := by
    ext
    · change (3 * p.1.val + p.2.val) / 3 = p.1.val; omega
    · change (3 * p.1.val + p.2.val) % 3 = p.2.val; omega
  right_inv k := by
    ext; change 3 * (k.val / 3) + k.val % 3 = k.val; omega

private def T {m : ℕ} (σ : Equiv.Perm (Fin (3 * m))) (i : Fin m) (r : Fin 3) : Fin (3 * m) :=
  σ (triEquiv m (i, r))

private def decode {m : ℕ} (σ : Equiv.Perm (Fin (3 * m))) (v : Fin (3 * m)) : Fin m × Fin 3 :=
  (triEquiv m).symm (σ.symm v)

private lemma T_decode {m : ℕ} (σ : Equiv.Perm (Fin (3 * m))) (v : Fin (3 * m)) :
    T σ (decode σ v).1 (decode σ v).2 = v := by simp [T, decode]

private lemma decode_T {m : ℕ} (σ : Equiv.Perm (Fin (3 * m))) (i : Fin m) (r : Fin 3) :
    decode σ (T σ i r) = (i, r) := by simp [T, decode]

private def cptU {m : ℕ} (σ : Equiv.Perm (Fin (3 * m))) :
    Fin (3 * m) ⊕ (Fin m × Fin 3) → Fin (3 * m)
  | .inl k => k
  | .inr (i, r) => T σ i r

private def cptV {m : ℕ} (hm : 0 < m) (σ : Equiv.Perm (Fin (3 * m))) :
    Fin (3 * m) ⊕ (Fin m × Fin 3) → Fin (3 * m)
  | .inl k => nextFin (by omega) k
  | .inr (i, r) => T σ i (nextFin (by decide) r)

private lemma cpt_deg {m : ℕ} (hm : 0 < m) (σ : Equiv.Perm (Fin (3 * m))) (x : Fin (3 * m)) :
    (Finset.univ.filter fun e => cptU σ e = x).card +
    (Finset.univ.filter fun e => cptV hm σ e = x).card = 4 := by
  have hU : (Finset.univ.filter fun e => cptU σ e = x).card = 2 := by
    have hset : (Finset.univ.filter fun e => cptU σ e = x) =
        {Sum.inl x, Sum.inr (decode σ x)} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      rcases e with k | ⟨i, r⟩
      · simp [cptU]
      · simp only [cptU, Sum.inr.injEq, reduceCtorEq, false_or]
        constructor
        · intro h; rw [← h, decode_T]
        · intro h
          have ht := congrArg (fun p => T σ p.1 p.2) h
          exact ht.trans (T_decode σ x)
    rw [hset, Finset.card_pair (by simp)]
  have hV : (Finset.univ.filter fun e => cptV hm σ e = x).card = 2 := by
    have hset : (Finset.univ.filter fun e => cptV hm σ e = x) =
        {Sum.inl (prevFin (by omega) x),
         Sum.inr ((decode σ x).1, prevFin (by decide) (decode σ x).2)} := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      rcases e with k | ⟨i, r⟩
      · simp only [cptV, Sum.inl.injEq, reduceCtorEq, or_false]
        constructor
        · intro h; rw [← h, prevFin_nextFin]
        · intro h; rw [h, nextFin_prevFin]
      · simp only [cptV, Sum.inr.injEq, reduceCtorEq, false_or]
        constructor
        · intro h
          have hd := congrArg (decode σ) h
          simp only [decode_T] at hd
          rcases Prod.mk.inj hd with ⟨hi, hr⟩
          exact Prod.ext hi (by
            have h1 := congrArg (prevFin (by decide)) hr
            rwa [prevFin_nextFin] at h1)
        · intro h
          rcases Prod.mk.inj h with ⟨hi, hr⟩
          rw [hi, hr, nextFin_prevFin, T_decode]
    rw [hset, Finset.card_pair (by simp)]
  omega

private def cycOut {n : ℕ} (hn : 0 < n) (O : Fin n → Bool) (v : Fin n) : ℕ :=
  (if O v = false then 1 else 0) + (if O (prevFin hn v) = true then 1 else 0)

private lemma tri_ext_count (a b c : Fin 3) :
    (Finset.univ.filter fun t : Fin 3 → Bool =>
      a.val + (if t 0 = false then 1 else 0) + (if t 2 = true then 1 else 0) = 2 ∧
      b.val + (if t 1 = false then 1 else 0) + (if t 0 = true then 1 else 0) = 2 ∧
      c.val + (if t 2 = false then 1 else 0) + (if t 1 = true then 1 else 0) = 2).card =
    (if a.val + b.val + c.val = 3 then 1 else 0) +
    (if a.val = 1 ∧ b.val = 1 ∧ c.val = 1 then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma cpt_eo_mod_four {m : ℕ} (hm : 0 < m) (σ : Equiv.Perm (Fin (3 * m))) :
    mCount (cptU σ) (cptV hm σ) (fun _ => 2) % 4 = 2 := by
  classical
  have hn : 0 < 3 * m := by omega
  -- Split orientation O : Fin (3*m) ⊕ (Fin m × Fin 3) → Bool into (OC, OT)
  have hsplit_eo : mCount (cptU σ) (cptV hm σ) (fun _ => 2) =
      ∑ OC : Fin (3 * m) → Bool,
        ∏ i : Fin m,
          ((if cycOut hn OC (T σ i 0) + cycOut hn OC (T σ i 1) + cycOut hn OC (T σ i 2) = 3
            then 1 else 0) +
           (if cycOut hn OC (T σ i 0) = 1 ∧ cycOut hn OC (T σ i 1) = 1 ∧ cycOut hn OC (T σ i 2) = 1
            then 1 else 0)) := by
    let Φ : (Fin (3 * m) ⊕ (Fin m × Fin 3) → Bool) ≃
        (Fin (3 * m) → Bool) × (Fin m → Fin 3 → Bool) :=
      { toFun := fun O => (fun k => O (.inl k), fun i r => O (.inr (i, r)))
        invFun := fun p e => match e with | .inl k => p.1 k | .inr (i, r) => p.2 i r
        left_inv := fun O => by funext e; cases e <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have hdeg_split : ∀ (O : Fin (3 * m) ⊕ (Fin m × Fin 3) → Bool) (i : Fin m) (r : Fin 3),
        mOutDeg (cptU σ) (cptV hm σ) O (T σ i r) =
        cycOut hn (Φ O).1 (T σ i r) +
          (if (Φ O).2 i r = false then 1 else 0) +
          (if (Φ O).2 i (prevFin (by decide) r) = true then 1 else 0) := by
      intro O i r
      unfold mOutDeg
      let x := T σ i r
      have hset : (Finset.univ.filter fun e => mTail (cptU σ) (cptV hm σ) O e = x) =
          ((Finset.univ.filter fun e => mTail (cptU σ) (cptV hm σ) O e = x) ∩
            {Sum.inl x, Sum.inl (prevFin hn x), Sum.inr (i, r),
             Sum.inr (i, prevFin (by decide) r)}) := by
        ext e
        simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun he => ⟨he, ?_⟩, fun h => h.1⟩
        rcases e with k | ⟨j, s⟩
        · simp only [mTail, cptU, cptV] at he
          cases hO : O (.inl k)
          · simp only [hO, Bool.false_eq_true, ↓reduceIte] at he
            exact Or.inl (congrArg Sum.inl he)
          · simp only [hO, ↓reduceIte] at he
            exact Or.inr (Or.inl (congrArg Sum.inl (by rw [← he, prevFin_nextFin])))
        · simp only [mTail, cptU, cptV] at he
          cases hO : O (.inr (j, s))
          · simp only [hO, Bool.false_eq_true, ↓reduceIte] at he
            have hd := congrArg (decode σ) he
            simp only [decode_T, x] at hd
            rcases Prod.mk.inj hd with ⟨rfl, rfl⟩
            exact Or.inr (Or.inr (Or.inl rfl))
          · simp only [hO, ↓reduceIte] at he
            have hd := congrArg (decode σ) he
            simp only [decode_T, x] at hd
            rcases Prod.mk.inj hd with ⟨rfl, hs⟩
            exact Or.inr (Or.inr (Or.inr (congrArg Sum.inr (Prod.ext rfl (by rw [← hs, prevFin_nextFin])))))
      have hne_c : x ≠ prevFin hn x := by
        intro h
        have h1 : (prevFin hn x).val = (x.val + 3 * m - 1) % (3 * m) := rfl
        have h2 := congrArg Fin.val h
        rw [h1] at h2
        by_cases hx0 : x.val = 0
        · rw [hx0] at h2
          have : 0 + 3 * m - 1 = 3 * m - 1 := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)] at h2; omega
        · have : x.val + 3 * m - 1 = (x.val - 1) + 3 * m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2; omega
      have hne_r : r ≠ prevFin (by decide) r := by fin_cases r <;> decide
      -- Count directly across the 4 distinct candidate edges
      let e1 : Fin (3 * m) ⊕ (Fin m × Fin 3) := Sum.inl x
      let e2 : Fin (3 * m) ⊕ (Fin m × Fin 3) := Sum.inl (prevFin hn x)
      let e3 : Fin (3 * m) ⊕ (Fin m × Fin 3) := Sum.inr (i, r)
      let e4 : Fin (3 * m) ⊕ (Fin m × Fin 3) := Sum.inr (i, prevFin (by decide) r)
      have h4 : (Finset.univ.filter fun e => mTail (cptU σ) (cptV hm σ) O e = x).card =
          (if mTail (cptU σ) (cptV hm σ) O e1 = x then 1 else 0) +
          (if mTail (cptU σ) (cptV hm σ) O e2 = x then 1 else 0) +
          (if mTail (cptU σ) (cptV hm σ) O e3 = x then 1 else 0) +
          (if mTail (cptU σ) (cptV hm σ) O e4 = x then 1 else 0) := by
        rw [hset]
        have hsub : ((Finset.univ.filter fun e => mTail (cptU σ) (cptV hm σ) O e = x) ∩
            ({e1, e2, e3, e4} : Finset _)) =
            ({e1, e2, e3, e4} : Finset _).filter (fun e => mTail (cptU σ) (cptV hm σ) O e = x) := by
          ext e; simp [and_comm]
        rw [hsub, Finset.card_filter]
        have d12 : e1 ≠ e2 := fun h => hne_c (Sum.inl.inj h)
        have d13 : e1 ≠ e3 := by simp [e1, e3]
        have d14 : e1 ≠ e4 := by simp [e1, e4]
        have d23 : e2 ≠ e3 := by simp [e2, e3]
        have d24 : e2 ≠ e4 := by simp [e2, e4]
        have d34 : e3 ≠ e4 := fun h => hne_r (Prod.mk.inj (Sum.inr.inj h)).2
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
          Finset.sum_singleton, d12, d13, d14, d23, d24, d34, or_self, not_false_eq_true]
        ring
      rw [h4]
      have hm1 : (mTail (cptU σ) (cptV hm σ) O e1 = x) ↔ (Φ O).1 x = false := by
        simp only [mTail, cptU, cptV, e1, Φ, Equiv.coe_fn_mk]
        cases O (.inl x)
        · simp
        · simp only [↓reduceIte, Bool.true_eq_false, iff_false]
          intro h
          have h1 := congrArg (prevFin hn) h
          rw [prevFin_nextFin] at h1
          exact hne_c h1
      have hm2 : (mTail (cptU σ) (cptV hm σ) O e2 = x) ↔ (Φ O).1 (prevFin hn x) = true := by
        simp only [mTail, cptU, cptV, e2, Φ, Equiv.coe_fn_mk]
        cases O (.inl (prevFin hn x))
        · simp [hne_c.symm]
        · simp [nextFin_prevFin]
      have hm3 : (mTail (cptU σ) (cptV hm σ) O e3 = x) ↔ (Φ O).2 i r = false := by
        simp only [mTail, cptU, cptV, e3, Φ, Equiv.coe_fn_mk, x]
        cases O (.inr (i, r))
        · simp
        · simp only [↓reduceIte, Bool.true_eq_false, iff_false]
          intro h
          have hd := congrArg (decode σ) h
          simp only [decode_T] at hd
          have hrr : nextFin (by decide) r = r := (Prod.mk.inj hd).2
          have h1 := congrArg (prevFin (by decide)) hrr
          rw [prevFin_nextFin] at h1
          exact hne_r h1
      have hm4 : (mTail (cptU σ) (cptV hm σ) O e4 = x) ↔
          (Φ O).2 i (prevFin (by decide) r) = true := by
        simp only [mTail, cptU, cptV, e4, Φ, Equiv.coe_fn_mk, x]
        cases O (.inr (i, prevFin (by decide) r))
        · simp only [Bool.false_eq_true, ↓reduceIte, iff_false]
          intro h
          have hd := congrArg (decode σ) h
          simp only [decode_T] at hd
          exact hne_r (Prod.mk.inj hd).2.symm
        · simp [nextFin_prevFin]
      simp only [hm1, hm2, hm3, hm4, cycOut, x]
    -- Now rewrite mCount via Φ and Fintype.prod_sum
    have hcard_Φ : mCount (cptU σ) (cptV hm σ) (fun _ => 2) =
        (Finset.univ.filter fun p : (Fin (3 * m) → Bool) × (Fin m → Fin 3 → Bool) =>
          ∀ i : Fin m, ∀ r : Fin 3,
            cycOut hn p.1 (T σ i r) + (if p.2 i r = false then 1 else 0) +
              (if p.2 i (prevFin (by decide) r) = true then 1 else 0) = 2).card := by
      unfold mCount
      refine Finset.card_bij (fun O _ => Φ O) ?_ ?_ ?_
      · intro O hO
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hO ⊢
        intro i r
        rw [← hdeg_split O i r]
        exact hO (T σ i r)
      · intro O₁ _ O₂ _ h; exact Φ.injective h
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨Φ.symm p, ?_, Φ.apply_symm_apply p⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro v
        have h := hdeg_split (Φ.symm p) (decode σ v).1 (decode σ v).2
        rw [T_decode, Φ.apply_symm_apply] at h
        rw [h]
        simpa [T_decode] using hp (decode σ v).1 (decode σ v).2
    rw [hcard_Φ, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun OC _ => ?_
    have hprod_ind :
        (∑ OT : Fin m → Fin 3 → Bool,
          if ∀ i : Fin m, ∀ r : Fin 3,
              cycOut hn OC (T σ i r) + (if OT i r = false then 1 else 0) +
                (if OT i (prevFin (by decide) r) = true then 1 else 0) = 2
          then (1 : ℕ) else 0) =
        ∏ i : Fin m,
          (Finset.univ.filter fun t : Fin 3 → Bool =>
            ∀ r : Fin 3, cycOut hn OC (T σ i r) + (if t r = false then 1 else 0) +
              (if t (prevFin (by decide) r) = true then 1 else 0) = 2).card := by
      simp_rw [Finset.card_filter]
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun OT _ => ?_
      by_cases hall : ∀ i : Fin m, ∀ r : Fin 3,
          cycOut hn OC (T σ i r) + (if OT i r = false then 1 else 0) +
            (if OT i (prevFin (by decide) r) = true then 1 else 0) = 2
      · rw [if_pos hall]
        simp [hall]
      · rw [if_neg hall]
        push Not at hall
        obtain ⟨i₀, r₀, hi₀⟩ := hall
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ i₀)
        rw [if_neg]; push Not; exact ⟨r₀, hi₀⟩
    rw [hprod_ind]
    refine Finset.prod_congr rfl fun i _ => ?_
    have hc_le : ∀ r : Fin 3, cycOut hn OC (T σ i r) < 3 := by
      intro r; unfold cycOut; split_ifs <;> omega
    have h3 := tri_ext_count
      ⟨cycOut hn OC (T σ i 0), hc_le 0⟩
      ⟨cycOut hn OC (T σ i 1), hc_le 1⟩
      ⟨cycOut hn OC (T σ i 2), hc_le 2⟩
    convert h3 using 2
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; exact ⟨h 0, h 1, h 2⟩
    · rintro ⟨h0, h1, h2⟩ r; fin_cases r <;> assumption
  rw [hsplit_eo]
  -- Expand ∏ i, (A i + B i) = ∑ I : Finset (Fin m), (∏ i ∈ I, A i) * (∏ i ∉ I, B i)
  have hexp : ∀ OC : Fin (3 * m) → Bool,
      (∏ i : Fin m,
        ((if cycOut hn OC (T σ i 0) + cycOut hn OC (T σ i 1) + cycOut hn OC (T σ i 2) = 3
          then 1 else 0) +
         (if cycOut hn OC (T σ i 0) = 1 ∧ cycOut hn OC (T σ i 1) = 1 ∧ cycOut hn OC (T σ i 2) = 1
          then 1 else 0))) =
      ∑ I : Finset (Fin m),
        if (∀ i ∈ I, cycOut hn OC (T σ i 0) + cycOut hn OC (T σ i 1) + cycOut hn OC (T σ i 2) = 3) ∧
           (∀ i ∉ I, cycOut hn OC (T σ i 0) = 1 ∧ cycOut hn OC (T σ i 1) = 1 ∧ cycOut hn OC (T σ i 2) = 1)
        then 1 else 0 := by
    intro OC
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun I _ => ?_
    by_cases hI :
        (∀ i ∈ I, cycOut hn OC (T σ i 0) + cycOut hn OC (T σ i 1) + cycOut hn OC (T σ i 2) = 3) ∧
        (∀ i ∉ I, cycOut hn OC (T σ i 0) = 1 ∧ cycOut hn OC (T σ i 1) = 1 ∧ cycOut hn OC (T σ i 2) = 1)
    · rw [if_pos hI]
      have h1 : ∀ i ∈ I, (if cycOut hn OC (T σ i 0) + cycOut hn OC (T σ i 1) + cycOut hn OC (T σ i 2) = 3 then 1 else 0) = 1 :=
        fun i hi => if_pos (hI.1 i hi)
      have h2 : ∀ i ∈ Finset.univ \ I, (if cycOut hn OC (T σ i 0) = 1 ∧ cycOut hn OC (T σ i 1) = 1 ∧ cycOut hn OC (T σ i 2) = 1 then 1 else 0) = 1 :=
        fun i hi => if_pos (hI.2 i (Finset.mem_sdiff.mp hi).2)
      rw [Finset.prod_eq_one h1, Finset.prod_eq_one h2, one_mul]
    · rw [if_neg hI]
      rw [not_and_or] at hI
      rcases hI with h1 | h2
      · have hex : ∃ i₀ ∈ I, ¬ (cycOut hn OC (T σ i₀ 0) + cycOut hn OC (T σ i₀ 1) + cycOut hn OC (T σ i₀ 2) = 3) := by
          by_contra hall; apply h1; intro i hi; by_contra hne; exact hall ⟨i, hi, hne⟩
        obtain ⟨i₀, hi₀, hne⟩ := hex
        rw [Finset.prod_eq_zero hi₀ (if_neg hne), zero_mul]
      · have hex : ∃ i₀ ∉ I, ¬ (cycOut hn OC (T σ i₀ 0) = 1 ∧ cycOut hn OC (T σ i₀ 1) = 1 ∧ cycOut hn OC (T σ i₀ 2) = 1) := by
          by_contra hall; apply h2; intro i hi; by_contra hne; exact hall ⟨i, hi, hne⟩
        obtain ⟨i₀, hi₀, hne⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i₀, hi₀⟩) (if_neg hne), mul_zero]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (∅ : Finset (Fin m)))]
  -- I = ∅ gives 2
  have hempty :
      (∑ OC : Fin (3 * m) → Bool,
        if (∀ i ∈ (∅ : Finset (Fin m)), cycOut hn OC (T σ i 0) + cycOut hn OC (T σ i 1) + cycOut hn OC (T σ i 2) = 3) ∧
           (∀ i ∉ (∅ : Finset (Fin m)), cycOut hn OC (T σ i 0) = 1 ∧ cycOut hn OC (T σ i 1) = 1 ∧ cycOut hn OC (T σ i 2) = 1)
        then 1 else 0) = 2 := by
    rw [← Finset.card_filter]
    have hset : (Finset.univ.filter fun OC : Fin (3 * m) → Bool =>
        (∀ i ∈ (∅ : Finset (Fin m)), cycOut hn OC (T σ i 0) + cycOut hn OC (T σ i 1) + cycOut hn OC (T σ i 2) = 3) ∧
        (∀ i ∉ (∅ : Finset (Fin m)), cycOut hn OC (T σ i 0) = 1 ∧ cycOut hn OC (T σ i 1) = 1 ∧ cycOut hn OC (T σ i 2) = 1)) =
        {fun _ => false, fun _ => true} := by
      ext OC
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        IsEmpty.forall_iff, not_false_eq_true, forall_true_left, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · intro h
        have hall : ∀ v : Fin (3 * m), cycOut hn OC v = 1 := by
          intro v
          have hv := h.2 (decode σ v).1
          have htd := T_decode σ v
          generalize h2 : (decode σ v).2 = r
          rw [h2] at htd
          fin_cases r
          · rw [← htd]; exact hv.1
          · rw [← htd]; exact hv.2.1
          · rw [← htd]; exact hv.2.2
        have hstep : ∀ v : Fin (3 * m), OC v = OC (prevFin hn v) := by
          intro v
          have hv := hall v
          unfold cycOut at hv
          cases h1 : OC v <;> cases h2 : OC (prevFin hn v) <;> simp_all
        have hconst : ∀ j : ℕ, (hj : j < 3 * m) → OC ⟨j, hj⟩ = OC ⟨0, hn⟩ := by
          intro j
          induction j with
          | zero => intro _; rfl
          | succ j ih =>
            intro hj
            have h1 := hstep ⟨j + 1, hj⟩
            have hp : prevFin hn ⟨j + 1, hj⟩ = ⟨j, by omega⟩ := by
              ext; simp only [prevFin]
              have : j + 1 + 3 * m - 1 = j + 3 * m := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hp, ih (by omega)] at h1
            exact h1
        cases h0 : OC ⟨0, hn⟩
        · left; funext v; rw [← h0]; exact hconst v.val v.isLt
        · right; funext v; rw [← h0]; exact hconst v.val v.isLt
      · rintro (rfl | rfl) <;> refine ⟨fun _ => trivial, fun i => by simp [cycOut]⟩
    rw [hset, Finset.card_pair]
    intro h
    have := congrFun h ⟨0, hn⟩
    simp at this
  -- Every nonempty I gives a 6-regular multigraph H_I, so 4 divides its count!
  have hnonempty : ∀ I ∈ Finset.univ.erase (∅ : Finset (Fin m)),
      4 ∣ ∑ OC : Fin (3 * m) → Bool,
        if (∀ i ∈ I, cycOut hn OC (T σ i 0) + cycOut hn OC (T σ i 1) + cycOut hn OC (T σ i 2) = 3) ∧
           (∀ i ∉ I, cycOut hn OC (T σ i 0) = 1 ∧ cycOut hn OC (T σ i 1) = 1 ∧ cycOut hn OC (T σ i 2) = 1)
        then 1 else 0 := by
    intro I hI
    have hIne : I.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hI).1
    let VI := {i : Fin m // i ∈ I}
    let EI := {v : Fin (3 * m) // (decode σ v).1 ∈ I}
    -- Next vertex in EI walking forward around Fin (3*m)
    have hex_next : ∀ v : Fin (3 * m),
        ∃ d : ℕ, 1 ≤ d ∧ d ≤ 3 * m ∧ (decode σ ((nextFin hn)^[d] v)).1 ∈ I := by
      intro v
      obtain ⟨i₀, hi₀⟩ := hIne
      let w := T σ i₀ 0
      let d := if v.val < w.val then w.val - v.val else 3 * m - v.val + w.val
      have hd1 : 1 ≤ d := by dsimp [d]; split_ifs <;> omega
      have hd2 : d ≤ 3 * m := by dsimp [d]; split_ifs <;> omega
      have hiter : ∀ t : ℕ, ((nextFin hn)^[t] v).val = (v.val + t) % (3 * m) := by
        intro t
        induction t with
        | zero => simp [Nat.mod_eq_of_lt v.isLt]
        | succ t ih =>
          rw [Function.iterate_succ_apply']
          change (((nextFin hn)^[t] v).val + 1) % (3 * m) = (v.val + (t + 1)) % (3 * m)
          rw [ih, Nat.mod_add_mod, Nat.add_assoc]
      have hreach : (nextFin hn)^[d] v = w := by
        ext
        rw [hiter]
        dsimp [d]
        split_ifs with hlt
        · have : v.val + (w.val - v.val) = w.val := by omega
          rw [this, Nat.mod_eq_of_lt w.isLt]
        · have : v.val + (3 * m - v.val + w.val) = w.val + 3 * m := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt w.isLt]
      refine ⟨d, hd1, hd2, ?_⟩
      rw [hreach, decode_T]
      exact hi₀
    let stepDist : Fin (3 * m) → ℕ := fun v =>
      Nat.find (show ∃ d : ℕ, 1 ≤ d ∧ (decode σ ((nextFin hn)^[d] v)).1 ∈ I from by
        obtain ⟨d, h1, _, h2⟩ := hex_next v; exact ⟨d, h1, h2⟩)
    have hstep_pos : ∀ v, 1 ≤ stepDist v := fun v => (Nat.find_spec (p := fun d =>
      1 ≤ d ∧ (decode σ ((nextFin hn)^[d] v)).1 ∈ I) _).1
    have hstep_mem : ∀ v, (decode σ ((nextFin hn)^[stepDist v] v)).1 ∈ I := fun v =>
      (Nat.find_spec (p := fun d => 1 ≤ d ∧ (decode σ ((nextFin hn)^[d] v)).1 ∈ I) _).2
    have hstep_min : ∀ v d, 1 ≤ d → d < stepDist v → (decode σ ((nextFin hn)^[d] v)).1 ∉ I := by
      intro v d hd1 hlt hm
      exact Nat.find_min _ hlt ⟨hd1, hm⟩
    let nextEI : EI → EI := fun e => ⟨(nextFin hn)^[stepDist e.1] e.1, hstep_mem e.1⟩
    -- nextEI is a bijection on EI!
    have hnext_inj : Function.Injective nextEI := by
      intro e₁ e₂ heq
      have hv : (nextFin hn)^[stepDist e₁.1] e₁.1 = (nextFin hn)^[stepDist e₂.1] e₂.1 :=
        congrArg Subtype.val heq
      have hprev_iter : ∀ t (x y : Fin (3 * m)),
          (nextFin hn)^[t] x = (nextFin hn)^[t] y → x = y := by
        intro t
        induction t with
        | zero => intro x y h; exact h
        | succ t ih =>
          intro x y h
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply'] at h
          have h1 : (nextFin hn)^[t] x = (nextFin hn)^[t] y := by
            have := congrArg (prevFin hn) h
            simpa [prevFin_nextFin] using this
          exact ih x y h1
      have hsp1 := hstep_pos e₁.1
      have hsp2 := hstep_pos e₂.1
      rcases lt_trichotomy (stepDist e₁.1) (stepDist e₂.1) with hlt | heq_d | hgt
      · exfalso
        have hsub : stepDist e₂.1 = stepDist e₁.1 + (stepDist e₂.1 - stepDist e₁.1) := by omega
        rw [hsub, Function.iterate_add_apply] at hv
        have hback := hprev_iter (stepDist e₁.1) _ _ hv
        have := hstep_min e₂.1 (stepDist e₂.1 - stepDist e₁.1) (by omega) (by omega)
        rw [← hback] at this
        exact this e₁.2
      · rw [heq_d] at hv
        exact Subtype.ext (hprev_iter _ _ _ hv)
      · exfalso
        have hsub : stepDist e₁.1 = stepDist e₂.1 + (stepDist e₁.1 - stepDist e₂.1) := by omega
        rw [hsub, Function.iterate_add_apply] at hv
        have hback := hprev_iter (stepDist e₂.1) _ _ hv
        have := hstep_min e₁.1 (stepDist e₁.1 - stepDist e₂.1) (by omega) (by omega)
        rw [hback] at this
        exact this e₂.2
    let nextEquiv : EI ≃ EI := Equiv.ofBijective nextEI (Finite.injective_iff_bijective.mp hnext_inj)
    let uI : EI → VI := fun e => ⟨(decode σ e.1).1, e.2⟩
    let vI : EI → VI := fun e => ⟨(decode σ (nextEI e).1).1, (nextEI e).2⟩
    -- Every vertex i ∈ VI has degree 6 in (uI, vI)
    have hdegI : ∀ i : VI,
        (Finset.univ.filter fun e : EI => uI e = i).card +
        (Finset.univ.filter fun e : EI => vI e = i).card = 6 := by
      intro i
      have hU : (Finset.univ.filter fun e : EI => uI e = i).card = 3 := by
        refine Finset.card_bij (fun e _ => (decode σ e.1).2) (fun _ _ => Finset.mem_univ _) ?_ ?_
        · intro e₁ he₁ e₂ he₂ hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, uI] at he₁ he₂
          apply Subtype.ext
          have hi1 : (decode σ e₁.1).1 = i.1 := congrArg Subtype.val he₁
          have hi2 : (decode σ e₂.1).1 = i.1 := congrArg Subtype.val he₂
          have hd : decode σ e₁.1 = decode σ e₂.1 := Prod.ext (hi1.trans hi2.symm) hr
          have := congrArg (fun p => T σ p.1 p.2) hd
          simpa [T_decode] using this
        · intro r _
          refine ⟨⟨T σ i.1 r, by simp [decode_T, i.2]⟩, ?_, by simp [decode_T]⟩
          simp [uI, decode_T]
      have hV : (Finset.univ.filter fun e : EI => vI e = i).card = 3 := by
        have hbij : (Finset.univ.filter fun e : EI => vI e = i).card =
            (Finset.univ.filter fun e : EI => uI e = i).card := by
          refine Finset.card_bij (fun e _ => nextEquiv e) ?_ ?_ ?_
          · intro e he; simpa [uI, vI, nextEquiv] using he
          · intro e₁ _ e₂ _ h; exact nextEquiv.injective h
          · intro e he
            refine ⟨nextEquiv.symm e, ?_, nextEquiv.apply_symm_apply e⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
            have hne : nextEI (nextEquiv.symm e) = e := nextEquiv.apply_symm_apply e
            simpa [vI, uI, hne] using he
        rw [hbij, hU]
      omega
    have hkI : 1 ≤ Fintype.card VI := by
      obtain ⟨i₀, hi₀⟩ := hIne
      exact Fintype.card_pos_iff.mpr ⟨⟨i₀, hi₀⟩⟩
    have h4I : 4 ∣ mCount uI vI (fun _ => 3) := four_dvd_mCount_three uI vI hkI hdegI
    -- Bijection between valid OC for I and Eulerian orientations of (uI, vI)
    have hcard_eq :
        (∑ OC : Fin (3 * m) → Bool,
          if (∀ i ∈ I, cycOut hn OC (T σ i 0) + cycOut hn OC (T σ i 1) + cycOut hn OC (T σ i 2) = 3) ∧
             (∀ i ∉ I, cycOut hn OC (T σ i 0) = 1 ∧ cycOut hn OC (T σ i 1) = 1 ∧ cycOut hn OC (T σ i 2) = 1)
          then 1 else 0) =
        mCount uI vI (fun _ => 3) := by
      rw [← Finset.card_filter]
      -- For each v : Fin (3*m), define its preceding EI vertex (last EI vertex ≤ v going backwards)
      have hback_ex : ∀ v : Fin (3 * m),
          ∃ d : ℕ, d < 3 * m ∧ (decode σ ((prevFin hn)^[d] v)).1 ∈ I := by
        intro v
        obtain ⟨i₀, hi₀⟩ := hIne
        let w := T σ i₀ 0
        let d := if w.val ≤ v.val then v.val - w.val else v.val + 3 * m - w.val
        have hiter : ∀ t : ℕ, (prevFin hn)^[t] v =
            ⟨(v.val + (3 * m) * t - t) % (3 * m), Nat.mod_lt _ hn⟩ := by
          intro t
          induction t with
          | zero => ext; simp [Nat.mod_eq_of_lt v.isLt]
          | succ t ih =>
            ext
            rw [Function.iterate_succ_apply', prevFin, ih]
            have hmod : ((v.val + 3 * m * t - t) % (3 * m) + 3 * m - 1) % (3 * m) =
                (v.val + 3 * m * (t + 1) - (t + 1)) % (3 * m) := by
              have hle : t ≤ 3 * m * t := by
                have := Nat.mul_le_mul_right t (show 1 ≤ 3 * m by omega); omega
              have h1 : ((v.val + 3 * m * t - t) % (3 * m) + (3 * m - 1)) % (3 * m) =
                  ((v.val + 3 * m * t - t) + (3 * m - 1)) % (3 * m) := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              have h2 : (v.val + 3 * m * t - t) % (3 * m) + 3 * m - 1 =
                  (v.val + 3 * m * t - t) % (3 * m) + (3 * m - 1) := by omega
              have h3 : (v.val + 3 * m * t - t) + (3 * m - 1) =
                  v.val + 3 * m * (t + 1) - (t + 1) := by
                have hm1 : 1 ≤ 3 * m := by omega
                have hmul : 3 * m * (t + 1) = 3 * m * t + 3 * m := by ring
                omega
              rw [h2, h1, h3]
            exact hmod
        refine ⟨d, by dsimp [d]; split_ifs <;> omega, ?_⟩
        have hreach : (prevFin hn)^[d] v = w := by
          ext
          rw [hiter]
          have hle : d ≤ 3 * m * d := by
            have := Nat.mul_le_mul_right d (show 1 ≤ 3 * m by omega); omega
          dsimp [d] at *
          split_ifs with h1
          · have : v.val + 3 * m * (v.val - w.val) - (v.val - w.val) =
                w.val + 3 * m * (v.val - w.val) := by omega
            rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt w.isLt]
          · have hpos_d : 1 ≤ v.val + 3 * m - w.val := by omega
            have hmul : 3 * m * (v.val + 3 * m - w.val) =
                3 * m * (v.val + 3 * m - w.val - 1) + 3 * m := by
              have h1 : v.val + 3 * m - w.val = (v.val + 3 * m - w.val - 1) + 1 := by omega
              conv_lhs => rw [h1]
              ring
            have : v.val + 3 * m * (v.val + 3 * m - w.val) - (v.val + 3 * m - w.val) =
                w.val + 3 * m * (v.val + 3 * m - w.val - 1) := by omega
            rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt w.isLt]
        rw [hreach, decode_T]; exact hi₀
      let backDist : Fin (3 * m) → ℕ := fun v => Nat.find (hback_ex v)
      let owner : Fin (3 * m) → EI := fun v =>
        ⟨(prevFin hn)^[backDist v] v, (Nat.find_spec (hback_ex v)).2⟩
      have howner_self : ∀ e : EI, owner e.1 = e := by
        intro e
        apply Subtype.ext
        have h0 : backDist e.1 = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' (hback_ex e.1) ⟨hn, e.2⟩)
        simp [owner, h0]
      have howner_step : ∀ v : Fin (3 * m), (decode σ v).1 ∉ I → owner v = owner (prevFin hn v) := by
        intro v hv
        apply Subtype.ext
        have hpos : 0 < backDist v := by
          by_contra h0
          have hz : backDist v = 0 := by omega
          have hsp := (Nat.find_spec (hback_ex v)).2
          change (decode σ ((prevFin hn)^[backDist v] v)).1 ∈ I at hsp
          rw [hz] at hsp; exact hv hsp
        have hspec := Nat.find_spec (hback_ex v)
        have hspec_lt : backDist v < 3 * m := hspec.1
        have hbd : backDist (prevFin hn v) = backDist v - 1 := by
          apply le_antisymm
          · apply Nat.find_min'
            refine ⟨by omega, ?_⟩
            have h1 : (prevFin hn)^[backDist v - 1] (prevFin hn v) = (prevFin hn)^[backDist v] v := by
              rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
            rw [h1]; exact hspec.2
          · by_contra hlt
            push Not at hlt
            have hsp := Nat.find_spec (hback_ex (prevFin hn v))
            have hsp_lt : backDist (prevFin hn v) < 3 * m := hsp.1
            have hlt' : backDist (prevFin hn v) + 1 < backDist v := by omega
            apply Nat.find_min (hback_ex v) hlt'
            refine ⟨by omega, ?_⟩
            rw [Function.iterate_succ_apply]; exact hsp.2
        simp only [owner, hbd]
        rw [← Function.iterate_succ_apply, Nat.succ_eq_add_one, Nat.sub_add_cancel hpos]
      have howner_prev_next : ∀ e : EI, owner (prevFin hn (nextEI e).1) = e := by
        intro e
        have haux : ∀ d : ℕ, d < stepDist e.1 → owner ((nextFin hn)^[d] e.1) = e := by
          intro d
          induction d with
          | zero => intro _; exact howner_self e
          | succ d ih =>
            intro hd
            have hnot : (decode σ ((nextFin hn)^[d + 1] e.1)).1 ∉ I :=
              hstep_min e.1 (d + 1) (by omega) hd
            rw [howner_step _ hnot, Function.iterate_succ_apply', prevFin_nextFin]
            exact ih (by omega)
        have hpos := hstep_pos e.1
        have h1 : prevFin hn (nextEI e).1 = (nextFin hn)^[stepDist e.1 - 1] e.1 := by
          change prevFin hn ((nextFin hn)^[stepDist e.1] e.1) = _
          conv_lhs => rw [← Nat.sub_add_cancel hpos, Function.iterate_succ_apply', prevFin_nextFin]
        rw [h1]
        exact haux (stepDist e.1 - 1) (by omega)
      -- Now give the explicit bijection OC ↦ (fun e : EI => OC e.1)
      refine Finset.card_bij (fun OC _ => fun e : EI => OC e.1) ?_ ?_ ?_
      · intro OC hOC
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hOC ⊢
        have hOC_const : ∀ v : Fin (3 * m), OC v = OC (owner v).1 := by
          intro v
          have hiter : ∀ d : ℕ, (∀ t < d, (decode σ ((prevFin hn)^[t] v)).1 ∉ I) →
              OC v = OC ((prevFin hn)^[d] v) := by
            intro d
            induction d with
            | zero => intro _; rfl
            | succ d ih =>
              intro hnot
              rw [ih (fun t ht => hnot t (by omega)), Function.iterate_succ_apply']
              have hnotd := hnot d (by omega)
              have hv1 : cycOut hn OC ((prevFin hn)^[d] v) = 1 := by
                have h := hOC.2 _ hnotd
                have htd := T_decode σ ((prevFin hn)^[d] v)
                generalize hr : (decode σ ((prevFin hn)^[d] v)).2 = r
                rw [hr] at htd
                fin_cases r
                · rw [← htd]; exact h.1
                · rw [← htd]; exact h.2.1
                · rw [← htd]; exact h.2.2
              unfold cycOut at hv1
              cases h1 : OC ((prevFin hn)^[d] v) <;>
                cases h2 : OC (prevFin hn ((prevFin hn)^[d] v)) <;> simp_all
          exact hiter (backDist v) (fun t ht hmem => Nat.find_min (hback_ex v) ht
            ⟨lt_trans ht (Nat.find_spec (hback_ex v)).1, hmem⟩)
        intro i
        have hi := hOC.1 i.1 i.2
        have hm : mOutDeg uI vI (fun e : EI => OC e.1) i =
            cycOut hn OC (T σ i.1 0) + cycOut hn OC (T σ i.1 1) + cycOut hn OC (T σ i.1 2) := by
          unfold mOutDeg
          have hsum_e : (Finset.univ.filter fun e : EI => mTail uI vI (fun e => OC e.1) e = i).card =
              (Finset.univ.filter fun e : EI => OC e.1 = false ∧ uI e = i).card +
              (Finset.univ.filter fun e : EI => OC e.1 = true ∧ vI e = i).card := by
            have hdisj : Disjoint
                (Finset.univ.filter fun e : EI => OC e.1 = false ∧ uI e = i)
                (Finset.univ.filter fun e : EI => OC e.1 = true ∧ vI e = i) := by
              rw [Finset.disjoint_left]; intro e h1 h2
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              rw [h1.1] at h2; exact absurd h2.1 (by decide)
            rw [← Finset.card_union_of_disjoint hdisj]
            congr 1; ext e
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            simp only [mTail]
            rcases Bool.eq_false_or_eq_true (OC e.1) with h | h <;> simp [h]
          rw [hsum_e]
          have hpart1 : (Finset.univ.filter fun e : EI => OC e.1 = false ∧ uI e = i).card =
              ∑ r : Fin 3, if OC (T σ i.1 r) = false then 1 else 0 := by
            rw [← Finset.card_filter]
            refine Finset.card_bij (fun e _ => (decode σ e.1).2) ?_ ?_ ?_
            · intro e he
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
              have hi_eq : (decode σ e.1).1 = i.1 := congrArg Subtype.val he.2
              rw [← hi_eq, T_decode]; exact he.1
            · intro e₁ he₁ e₂ he₂ hr
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
              apply Subtype.ext
              have hi1 : (decode σ e₁.1).1 = i.1 := congrArg Subtype.val he₁.2
              have hi2 : (decode σ e₂.1).1 = i.1 := congrArg Subtype.val he₂.2
              have hd : decode σ e₁.1 = decode σ e₂.1 := Prod.ext (hi1.trans hi2.symm) hr
              have := congrArg (fun p => T σ p.1 p.2) hd
              simpa [T_decode] using this
            · intro r hr
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
              exact ⟨⟨T σ i.1 r, by simp [decode_T, i.2]⟩,
                by simp [uI, decode_T, hr], by simp [decode_T]⟩
          have hpart2 : (Finset.univ.filter fun e : EI => OC e.1 = true ∧ vI e = i).card =
              ∑ r : Fin 3, if OC (prevFin hn (T σ i.1 r)) = true then 1 else 0 := by
            rw [← Finset.card_filter]
            refine Finset.card_bij (fun e _ => (decode σ (nextEI e).1).2) ?_ ?_ ?_
            · intro e he
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
              have hi_eq : (decode σ (nextEI e).1).1 = i.1 := congrArg Subtype.val he.2
              rw [← hi_eq, T_decode, hOC_const (prevFin hn (nextEI e).1), howner_prev_next e]
              exact he.1
            · intro e₁ he₁ e₂ he₂ hr
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
              apply hnext_inj
              apply Subtype.ext
              have hi1 : (decode σ (nextEI e₁).1).1 = i.1 := congrArg Subtype.val he₁.2
              have hi2 : (decode σ (nextEI e₂).1).1 = i.1 := congrArg Subtype.val he₂.2
              have hd : decode σ (nextEI e₁).1 = decode σ (nextEI e₂).1 :=
                Prod.ext (hi1.trans hi2.symm) hr
              have := congrArg (fun p => T σ p.1 p.2) hd
              simpa [T_decode] using this
            · intro r hr
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
              let eTarget : EI := ⟨T σ i.1 r, by simp [decode_T, i.2]⟩
              let e := nextEquiv.symm eTarget
              have hne_eq : nextEI e = eTarget := nextEquiv.apply_symm_apply eTarget
              refine ⟨e, ?_, by simp [hne_eq, eTarget, decode_T]⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, vI, hne_eq, eTarget,
                decode_T]
              refine ⟨?_, rfl⟩
              have h1 := hOC_const (prevFin hn (nextEI e).1)
              rw [howner_prev_next e, hne_eq] at h1
              exact h1.symm.trans hr
          rw [hpart1, hpart2, Fin.sum_univ_three, Fin.sum_univ_three]
          unfold cycOut; omega
        rw [hm, hi]
      · intro OC₁ hOC₁ OC₂ hOC₂ hEq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hOC₁ hOC₂
        have hconst : ∀ OC,
            (∀ i ∉ I, cycOut hn OC (T σ i 0) = 1 ∧ cycOut hn OC (T σ i 1) = 1 ∧ cycOut hn OC (T σ i 2) = 1) →
            ∀ v : Fin (3 * m), OC v = OC (owner v).1 := by
          intro OC hOC v
          have hiter : ∀ d : ℕ, (∀ t < d, (decode σ ((prevFin hn)^[t] v)).1 ∉ I) →
              OC v = OC ((prevFin hn)^[d] v) := by
            intro d
            induction d with
            | zero => intro _; rfl
            | succ d ih =>
              intro hnot
              rw [ih (fun t ht => hnot t (by omega)), Function.iterate_succ_apply']
              have hnotd := hnot d (by omega)
              have hv1 : cycOut hn OC ((prevFin hn)^[d] v) = 1 := by
                have h := hOC _ hnotd
                have htd := T_decode σ ((prevFin hn)^[d] v)
                generalize hr : (decode σ ((prevFin hn)^[d] v)).2 = r
                rw [hr] at htd
                fin_cases r
                · rw [← htd]; exact h.1
                · rw [← htd]; exact h.2.1
                · rw [← htd]; exact h.2.2
              unfold cycOut at hv1
              cases h1 : OC ((prevFin hn)^[d] v) <;>
                cases h2 : OC (prevFin hn ((prevFin hn)^[d] v)) <;> simp_all
          exact hiter (backDist v) (fun t ht hmem => Nat.find_min (hback_ex v) ht
            ⟨lt_trans ht (Nat.find_spec (hback_ex v)).1, hmem⟩)
        funext v
        rw [hconst OC₁ hOC₁.2 v, hconst OC₂ hOC₂.2 v]
        exact congrFun hEq (owner v)
      · intro OI hOI
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hOI
        let OC : Fin (3 * m) → Bool := fun v => OI (owner v)
        refine ⟨OC, ?_, by funext e; simp [OC, howner_self]⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · intro i hi
          have hi' := hOI ⟨i, hi⟩
          have hm : mOutDeg uI vI OI ⟨i, hi⟩ =
              cycOut hn OC (T σ i 0) + cycOut hn OC (T σ i 1) + cycOut hn OC (T σ i 2) := by
            unfold mOutDeg
            have hsum_e : (Finset.univ.filter fun e : EI => mTail uI vI OI e = ⟨i, hi⟩).card =
                (Finset.univ.filter fun e : EI => OI e = false ∧ uI e = ⟨i, hi⟩).card +
                (Finset.univ.filter fun e : EI => OI e = true ∧ vI e = ⟨i, hi⟩).card := by
              have hdisj : Disjoint
                  (Finset.univ.filter fun e : EI => OI e = false ∧ uI e = ⟨i, hi⟩)
                  (Finset.univ.filter fun e : EI => OI e = true ∧ vI e = ⟨i, hi⟩) := by
                rw [Finset.disjoint_left]; intro e h1 h2
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                rw [h1.1] at h2; exact absurd h2.1 (by decide)
              rw [← Finset.card_union_of_disjoint hdisj]
              congr 1; ext e
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
              simp only [mTail]
              rcases Bool.eq_false_or_eq_true (OI e) with h | h <;> simp [h]
            rw [hsum_e]
            have hpart1 : (Finset.univ.filter fun e : EI => OI e = false ∧ uI e = ⟨i, hi⟩).card =
                ∑ r : Fin 3, if OC (T σ i r) = false then 1 else 0 := by
              rw [← Finset.card_filter]
              refine Finset.card_bij (fun e _ => (decode σ e.1).2) ?_ ?_ ?_
              · intro e he
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
                have hi_eq : (decode σ e.1).1 = i := congrArg Subtype.val he.2
                rw [← hi_eq, T_decode]; simp [OC, howner_self, he.1]
              · intro e₁ he₁ e₂ he₂ hr
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
                apply Subtype.ext
                have hi1 : (decode σ e₁.1).1 = i := congrArg Subtype.val he₁.2
                have hi2 : (decode σ e₂.1).1 = i := congrArg Subtype.val he₂.2
                have hd : decode σ e₁.1 = decode σ e₂.1 := Prod.ext (hi1.trans hi2.symm) hr
                have := congrArg (fun p => T σ p.1 p.2) hd
                simpa [T_decode] using this
              · intro r hr
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
                let e : EI := ⟨T σ i r, by simp [decode_T, hi]⟩
                refine ⟨e, ?_, by simp [e, decode_T]⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨?_, Subtype.ext (by simp [uI, e, decode_T])⟩
                have hown : owner e.1 = e := howner_self e
                simpa [OC, e, hown] using hr
            have hpart2 : (Finset.univ.filter fun e : EI => OI e = true ∧ vI e = ⟨i, hi⟩).card =
                ∑ r : Fin 3, if OC (prevFin hn (T σ i r)) = true then 1 else 0 := by
              rw [← Finset.card_filter]
              refine Finset.card_bij (fun e _ => (decode σ (nextEI e).1).2) ?_ ?_ ?_
              · intro e he
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
                have hi_eq : (decode σ (nextEI e).1).1 = i := congrArg Subtype.val he.2
                rw [← hi_eq, T_decode]
                simp [OC, howner_prev_next e, he.1]
              · intro e₁ he₁ e₂ he₂ hr
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he₁ he₂
                apply hnext_inj
                apply Subtype.ext
                have hi1 : (decode σ (nextEI e₁).1).1 = i := congrArg Subtype.val he₁.2
                have hi2 : (decode σ (nextEI e₂).1).1 = i := congrArg Subtype.val he₂.2
                have hd : decode σ (nextEI e₁).1 = decode σ (nextEI e₂).1 :=
                  Prod.ext (hi1.trans hi2.symm) hr
                have := congrArg (fun p => T σ p.1 p.2) hd
                simpa [T_decode] using this
              · intro r hr
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
                let eTarget : EI := ⟨T σ i r, by simp [decode_T, hi]⟩
                let e := nextEquiv.symm eTarget
                have hne_eq : nextEI e = eTarget := nextEquiv.apply_symm_apply eTarget
                refine ⟨e, ?_, by simp [hne_eq, eTarget, decode_T]⟩
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨?_, Subtype.ext (by simp [vI, hne_eq, eTarget, decode_T])⟩
                have h1 : OC (prevFin hn (nextEI e).1) = OI e := by
                  simp [OC, howner_prev_next e]
                rw [hne_eq] at h1
                exact h1.symm.trans hr
            rw [hpart1, hpart2, Fin.sum_univ_three, Fin.sum_univ_three]
            unfold cycOut; omega
          rw [← hm, hi']
        · intro i hi
          have h1 : ∀ r : Fin 3, cycOut hn OC (T σ i r) = 1 := by
            intro r
            have hnot : (decode σ (T σ i r)).1 ∉ I := by simp [decode_T, hi]
            have hown := howner_step (T σ i r) hnot
            unfold cycOut
            simp only [OC, hown]
            rcases Bool.eq_false_or_eq_true (OI (owner (prevFin hn (T σ i r)))) with h | h <;> simp [h]
          exact ⟨h1 0, h1 1, h1 2⟩
    rw [hcard_eq]
    exact h4I
  rw [hempty]
  have hsum_dvd : 4 ∣ ∑ I ∈ Finset.univ.erase (∅ : Finset (Fin m)),
      ∑ OC : Fin (3 * m) → Bool,
        if (∀ i ∈ I, cycOut hn OC (T σ i 0) + cycOut hn OC (T σ i 1) + cycOut hn OC (T σ i 2) = 3) ∧
           (∀ i ∉ I, cycOut hn OC (T σ i 0) = 1 ∧ cycOut hn OC (T σ i 1) = 1 ∧ cycOut hn OC (T σ i 2) = 1)
        then 1 else 0 :=
    Finset.dvd_sum hnonempty
  obtain ⟨q, hq⟩ := hsum_dvd
  rw [hq]
  omega

private lemma exists_proper_three_coloring {m : ℕ} (hm : 0 < m)
    (σ : Equiv.Perm (Fin (3 * m))) :
    ∃ col : Fin (3 * m) → Fin 3,
      (∀ k : Fin (3 * m), col k ≠ col (nextFin (by omega) k)) ∧
      (∀ i : Fin m, ∀ r₁ r₂ : Fin 3, r₁ ≠ r₂ → col (T σ i r₁) ≠ col (T σ i r₂)) := by
  classical
  have hn : 0 < 3 * m := by omega
  let E := Fin (3 * m) ⊕ (Fin m × Fin 3)
  let poly : (Fin (3 * m) → Fin 3) → ℤ := fun col =>
    ∏ e : E, (((col (cptU σ e) : ℕ) : ℤ) - ((col (cptV hm σ e) : ℕ) : ℤ))
  -- Expand poly over orientations O : E → Bool
  have hexp : ∀ col : Fin (3 * m) → Fin 3,
      poly col =
      ∑ O : E → Bool,
        (∏ e : E, if O e = true then (-1 : ℤ) else 1) *
        ∏ v : Fin (3 * m), ((col v : ℕ) : ℤ) ^ mOutDeg (cptU σ) (cptV hm σ) O v := by
    intro col
    have hterm : ∀ e : E,
        (((col (cptU σ e) : ℕ) : ℤ) - ((col (cptV hm σ e) : ℕ) : ℤ)) =
        ∑ b : Bool, (if b = true then (-1 : ℤ) else 1) *
          ((col (if b then cptV hm σ e else cptU σ e) : ℕ) : ℤ) := by
      intro e; simp; ring
    simp only [poly]
    simp_rw [hterm, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun O _ => ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    have hfib := Finset.prod_fiberwise_of_maps_to
      (s := (Finset.univ : Finset E)) (t := (Finset.univ : Finset (Fin (3 * m))))
      (g := mTail (cptU σ) (cptV hm σ) O) (fun _ _ => Finset.mem_univ _)
      (fun e => ((col (mTail (cptU σ) (cptV hm σ) O e) : ℕ) : ℤ))
    change (∏ e : E, ((col (mTail (cptU σ) (cptV hm σ) O e) : ℕ) : ℤ)) = _
    rw [← hfib]
    refine Finset.prod_congr rfl fun v _ => ?_
    have hconst : ∀ e ∈ Finset.univ.filter (fun e => mTail (cptU σ) (cptV hm σ) O e = v),
        ((col (mTail (cptU σ) (cptV hm σ) O e) : ℕ) : ℤ) = ((col v : ℕ) : ℤ) := by
      intro e he; rw [(Finset.mem_filter.mp he).2]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const]
    rfl
  -- Apply finite difference operator
  have hfd :
      (∑ col : Fin (3 * m) → Fin 3, (∏ v : Fin (3 * m), fdWeight (col v)) * poly col) =
      (2 : ℤ) ^ (3 * m) *
        ∑ O ∈ Finset.univ.filter (fun O : E → Bool => ∀ v, mOutDeg (cptU σ) (cptV hm σ) O v = 2),
          ∏ e : E, if O e = true then (-1 : ℤ) else 1 := by
    simp_rw [hexp, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ O : E → Bool,
        (∑ col : Fin (3 * m) → Fin 3,
          (∏ v : Fin (3 * m), fdWeight (col v)) *
            ((∏ e : E, if O e = true then (-1 : ℤ) else 1) *
              ∏ v : Fin (3 * m), ((col v : ℕ) : ℤ) ^ mOutDeg (cptU σ) (cptV hm σ) O v)) =
        if (∀ v, mOutDeg (cptU σ) (cptV hm σ) O v = 2) then
          (2 : ℤ) ^ (3 * m) * (∏ e : E, if O e = true then (-1 : ℤ) else 1)
        else 0 := by
      intro O
      have hrearr :
          (∑ col : Fin (3 * m) → Fin 3,
            (∏ v : Fin (3 * m), fdWeight (col v)) *
              ((∏ e : E, if O e = true then (-1 : ℤ) else 1) *
                ∏ v : Fin (3 * m), ((col v : ℕ) : ℤ) ^ mOutDeg (cptU σ) (cptV hm σ) O v)) =
          (∏ e : E, if O e = true then (-1 : ℤ) else 1) *
            ∑ col : Fin (3 * m) → Fin 3,
              (∏ v : Fin (3 * m), fdWeight (col v)) *
                ∏ v : Fin (3 * m), ((col v : ℕ) : ℤ) ^ mOutDeg (cptU σ) (cptV hm σ) O v := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun col _ => by ring
      rw [hrearr]
      have hsum : ∑ v : Fin (3 * m), mOutDeg (cptU σ) (cptV hm σ) O v = 2 * (3 * m) := by
        have h := Finset.card_eq_sum_card_fiberwise
          (f := mTail (cptU σ) (cptV hm σ) O)
          (s := (Finset.univ : Finset E)) (t := (Finset.univ : Finset (Fin (3 * m))))
          (fun _ _ => Finset.mem_univ _)
        simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
        change ∑ v : Fin (3 * m), (Finset.univ.filter fun e => mTail (cptU σ) (cptV hm σ) O e = v).card = _
        omega
      rw [fd_monomial _ hsum]
      split_ifs <;> ring
    simp_rw [hinner]
    rw [← Finset.sum_filter, ← Finset.mul_sum]
  -- Show the signed sum over EO_D is ≡ 2 (mod 4), hence ≠ 0!
  let EO := Finset.univ.filter fun O : E → Bool => ∀ v, mOutDeg (cptU σ) (cptV hm σ) O v = 2
  let EO_odd := EO.filter fun O => (Finset.univ.filter fun e : E => O e = true).card % 2 = 1
  have hEO_odd_even : Even EO_odd.card := by
    apply card_even_of_fixedPointFree_invol EO_odd (fun O e => !O e)
    · intro O hO
      simp only [EO_odd, EO, Finset.mem_filter, Finset.mem_univ, true_and] at hO ⊢
      refine ⟨fun v => ?_, ?_⟩
      · have hrev : mOutDeg (cptU σ) (cptV hm σ) O v +
            mOutDeg (cptU σ) (cptV hm σ) (fun e => !O e) v = 4 := by
          have hsp : ∀ e : E,
              (if mTail (cptU σ) (cptV hm σ) O e = v then 1 else 0) +
              (if mTail (cptU σ) (cptV hm σ) (fun e => !O e) e = v then 1 else 0) =
              (if cptU σ e = v then 1 else 0) + (if cptV hm σ e = v then 1 else 0) := by
            intro e
            simp only [mTail]
            rcases Bool.eq_false_or_eq_true (O e) with hOe | hOe <;>
              by_cases hu : cptU σ e = v <;> by_cases hv : cptV hm σ e = v <;> simp [hOe, hu, hv]
          have hsum : (∑ e : E, ((if mTail (cptU σ) (cptV hm σ) O e = v then 1 else 0) +
              (if mTail (cptU σ) (cptV hm σ) (fun e => !O e) e = v then 1 else 0))) =
              ∑ e : E, ((if cptU σ e = v then 1 else 0) + (if cptV hm σ e = v then 1 else 0)) :=
            Finset.sum_congr rfl fun e _ => hsp e
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
          simp only [← Finset.card_filter] at hsum
          have hd := cpt_deg hm σ v
          change mOutDeg (cptU σ) (cptV hm σ) O v +
            mOutDeg (cptU σ) (cptV hm σ) (fun e => !O e) v =
            (Finset.univ.filter fun e => cptU σ e = v).card +
            (Finset.univ.filter fun e => cptV hm σ e = v).card at hsum
          omega
        have h1 : mOutDeg (cptU σ) (cptV hm σ) O v = 2 := hO.1 v
        change mOutDeg (cptU σ) (cptV hm σ) (fun e => !O e) v = 2
        omega
      · have htot := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset E)) (p := fun e => O e = true)
        have hEcard : (Finset.univ : Finset E).card = 6 * m := by
          simp only [Finset.card_univ, E, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
          omega
        rw [hEcard] at htot
        have hnot : (Finset.univ.filter fun e : E => (!O e) = true) =
            Finset.univ.filter fun e : E => ¬ O e = true := by
          ext e; cases O e <;> simp
        rw [hnot]; omega
    · intro O _; funext e; simp
    · intro O _ h
      have := congrFun h (Sum.inl ⟨0, hn⟩)
      simp at this
  have hsign_sum :
      (∑ O ∈ EO, ∏ e : E, if O e = true then (-1 : ℤ) else 1) =
      (EO.card : ℤ) - 2 * (EO_odd.card : ℤ) := by
    have hprod : ∀ O : E → Bool,
        (∏ e : E, if O e = true then (-1 : ℤ) else 1) =
        if (Finset.univ.filter fun e : E => O e = true).card % 2 = 1 then -1 else 1 := by
      intro O
      have h1 : (∏ e : E, if O e = true then (-1 : ℤ) else 1) =
          (-1 : ℤ) ^ (Finset.univ.filter fun e : E => O e = true).card := by
        rw [← Finset.prod_filter, Finset.prod_const]
      rw [h1]
      rcases Nat.even_or_odd (Finset.univ.filter fun e : E => O e = true).card with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk, show k + k = 2 * k by omega, if_neg (by omega), pow_mul]; norm_num
      · rw [hk, if_pos (by omega), pow_add, pow_mul]; norm_num
    simp_rw [hprod]
    have hpart := (Finset.sum_filter_add_sum_filter_not EO
      (fun O => (Finset.univ.filter fun e : E => O e = true).card % 2 = 1)
      (fun O => if (Finset.univ.filter fun e : E => O e = true).card % 2 = 1 then (-1 : ℤ) else 1)).symm
    rw [hpart]
    have h1 : (∑ O ∈ EO_odd, if (Finset.univ.filter fun e : E => O e = true).card % 2 = 1 then (-1 : ℤ) else 1) =
        -(EO_odd.card : ℤ) := by
      rw [Finset.sum_congr rfl (fun O hO => if_pos (Finset.mem_filter.mp hO).2),
        Finset.sum_const, nsmul_eq_mul]; ring
    have h2 : (∑ O ∈ EO.filter (fun O => ¬ (Finset.univ.filter fun e : E => O e = true).card % 2 = 1),
        if (Finset.univ.filter fun e : E => O e = true).card % 2 = 1 then (-1 : ℤ) else 1) =
        ((EO.filter (fun O => ¬ (Finset.univ.filter fun e : E => O e = true).card % 2 = 1)).card : ℤ) := by
      rw [Finset.sum_congr rfl (fun O hO => if_neg (Finset.mem_filter.mp hO).2),
        Finset.sum_const, nsmul_eq_mul]; ring
    have hcard_add := Finset.card_filter_add_card_filter_not
      (s := EO) (p := fun O => (Finset.univ.filter fun e : E => O e = true).card % 2 = 1)
    change EO_odd.card + (EO.filter (fun O => ¬ (Finset.univ.filter fun e : E => O e = true).card % 2 = 1)).card =
      EO.card at hcard_add
    rw [h1, h2]
    omega
  have hsum_ne : (∑ O ∈ EO, ∏ e : E, if O e = true then (-1 : ℤ) else 1) ≠ 0 := by
    rw [hsign_sum]
    have hmod : EO.card % 4 = 2 := by simpa [EO, mCount] using cpt_eo_mod_four hm σ
    obtain ⟨k, hk⟩ := hEO_odd_even
    omega
  have hfd_ne : (∑ col : Fin (3 * m) → Fin 3, (∏ v : Fin (3 * m), fdWeight (col v)) * poly col) ≠ 0 := by
    rw [hfd]
    exact mul_ne_zero (pow_ne_zero _ (by decide)) hsum_ne
  -- Extract a coloring with poly col ≠ 0
  have hex_col : ∃ col : Fin (3 * m) → Fin 3, poly col ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply hfd_ne
    simp [hzero]
  obtain ⟨col, hcol⟩ := hex_col
  refine ⟨col, ?_, ?_⟩
  · intro k heq
    apply hcol
    apply Finset.prod_eq_zero (Finset.mem_univ (Sum.inl k))
    simp [cptU, cptV, heq]
  · intro i r₁ r₂ hne heq
    apply hcol
    have hcase : r₂ = nextFin (by decide) r₁ ∨ r₁ = nextFin (by decide) r₂ := by
      revert hne
      fin_cases r₁ <;> fin_cases r₂ <;> decide
    rcases hcase with rfl | rfl
    · apply Finset.prod_eq_zero (Finset.mem_univ (Sum.inr (i, r₁)))
      simp [cptU, cptV, heq]
    · apply Finset.prod_eq_zero (Finset.mem_univ (Sum.inr (i, r₂)))
      simp [cptU, cptV, heq]

/-! ### Part 4: Reducing a cycle with classes of size ≥ 3 to `Fin (3 * m)` -/

private def cycAdj {V : Type*} (l : List V) (x y : V) : Prop :=
  ∃ i : Fin l.length, l[i.val] = x ∧ l[(i.val + 1) % l.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) = y

private lemma cycAdj_filter {V : Type*} (l : List V) (p : V → Bool) {x y : V}
    (hne : x ≠ y) (hxy : cycAdj l x y) (hx : p x = true) (hy : p y = true) :
    cycAdj (l.filter p) x y := by
  obtain ⟨⟨i, hi⟩, hxi, hyi⟩ := hxy
  by_cases hlt : i + 1 < l.length
  · simp only [Nat.mod_eq_of_lt hlt] at hyi
    have hl : l = l.take i ++ [x, y] ++ l.drop (i + 2) := by
      have h1 := (List.take_append_drop i l).symm
      have hdrop : l.drop i = x :: y :: l.drop (i + 2) := by
        rw [← hxi, ← hyi]
        rw [List.drop_eq_getElem_cons hi, List.drop_eq_getElem_cons hlt]
      rw [hdrop] at h1
      simpa [List.append_assoc] using h1
    have hflt : l.filter p = (l.take i).filter p ++ [x, y] ++ (l.drop (i + 2)).filter p := by
      conv_lhs => rw [hl]
      simp [List.filter_append, hx, hy]
    let j := ((l.take i).filter p).length
    have hj1 : j < (l.filter p).length := by rw [hflt]; simp [j]
    have hj2 : j + 1 < (l.filter p).length := by rw [hflt]; simp [j]
    refine ⟨⟨j, hj1⟩, ?_, ?_⟩
    · simp only [hflt, j]
      simp [List.append_assoc]
    · simp only [Nat.mod_eq_of_lt hj2]
      simp only [hflt, j]
      simp [List.append_assoc]
  · have hi_last : i + 1 = l.length := by omega
    simp only [hi_last, Nat.mod_self] at hyi
    have hlen2 : 2 ≤ l.length := by
      by_contra hlt2
      have hi0 : i = 0 := by omega
      subst hi0
      exact hne (hxi.symm.trans hyi)
    have hl : l = [y] ++ (l.drop 1).take (l.length - 2) ++ [x] := by
      have h1 : l = l[0] :: l.drop 1 := by
        rw [← List.drop_eq_getElem_cons (by omega)]; simp
      have h2 : l.drop 1 = (l.drop 1).take (l.length - 2) ++ (l.drop 1).drop (l.length - 2) :=
        (List.take_append_drop _ _).symm
      have h3 : (l.drop 1).drop (l.length - 2) = [x] := by
        rw [List.drop_drop, show 1 + (l.length - 2) = i by omega]
        rw [List.drop_eq_getElem_cons hi, hxi]
        have : l.drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
        rw [this]
      rw [h3] at h2
      rw [hyi] at h1
      rw [h1, h2]
      simp
    have hflt : l.filter p = [y] ++ ((l.drop 1).take (l.length - 2)).filter p ++ [x] := by
      conv_lhs => rw [hl]
      simp [List.filter_append, hx, hy]
    let j := (l.filter p).length - 1
    have hflen : 2 ≤ (l.filter p).length := by rw [hflt]; simp
    refine ⟨⟨j, by omega⟩, ?_, ?_⟩
    · simp only [hflt, j]
      simp
    · have hjmod : (j + 1) % (l.filter p).length = 0 := by
        have : j + 1 = (l.filter p).length := by omega
        rw [this, Nat.mod_self]
      have h0 : (l.filter p)[(j + 1) % (l.filter p).length]'(Nat.mod_lt _ (by omega)) =
          (l.filter p)[0]'(by omega) := by
        congr 1
      rw [h0]
      simp [hflt]

private lemma mem_edges_consecutive_support {V : Type*} {G : SimpleGraph V} {a b : V}
    (w : G.Walk a b) {x y : V} (h : s(x, y) ∈ w.edges) :
    ∃ l₁ l₂ : List V, w.support = l₁ ++ [x, y] ++ l₂ ∨ w.support = l₁ ++ [y, x] ++ l₂ := by
  induction w with
  | nil => simp at h
  | @cons u v z huv p ih =>
    rw [Walk.edges_cons, List.mem_cons] at h
    rcases h with heq | hmem
    · rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨[], p.support.tail, Or.inl ?_⟩
        rw [Walk.support_cons, ← Walk.cons_tail_support]
        rfl
      · refine ⟨[], p.support.tail, Or.inr ?_⟩
        rw [Walk.support_cons, ← Walk.cons_tail_support]
        rfl
    · obtain ⟨l₁, l₂, hl⟩ := ih hmem
      refine ⟨u :: l₁, l₂, ?_⟩
      rw [Walk.support_cons]
      rcases hl with hl | hl
      · exact Or.inl (by rw [hl]; rfl)
      · exact Or.inr (by rw [hl]; rfl)

private lemma cycle_adj_imp_cycAdj_tail {V : Type*} {G : SimpleGraph V} {u : V}
    (c : G.Walk u u) (hc : c.IsCycle) {x y : V} (h : c.toSubgraph.Adj x y) :
    cycAdj c.support.tail x y ∨ cycAdj c.support.tail y x := by
  have he : s(x, y) ∈ c.edges := Walk.adj_toSubgraph_iff_mem_edges.mp h
  obtain ⟨l₁, l₂, hl⟩ := mem_edges_consecutive_support c he
  have hcons : c.support = u :: c.support.tail := (Walk.cons_tail_support c).symm
  have hne_tail : c.support.tail ≠ [] := by
    intro hnil
    have hlen : c.support.length = c.length + 1 := c.length_support
    have h3 : 3 ≤ c.length := hc.three_le_length
    rw [hcons, hnil] at hlen
    simp only [List.length_cons, List.length_nil] at hlen
    omega
  have hlast : c.support.tail.getLast hne_tail = u := by
    have h1 := c.getLast_support
    have h2 : c.support.getLast (Walk.support_ne_nil c) = c.support.tail.getLast hne_tail := by
      have hne1 : u :: c.support.tail ≠ [] := List.cons_ne_nil u c.support.tail
      have hgl : (u :: c.support.tail).getLast hne1 = c.support.tail.getLast hne_tail :=
        List.getLast_cons hne_tail
      rw [← hgl]
      congr 1
    rw [← h2, h1]
  have hpair : ∀ a b : V, c.support = l₁ ++ [a, b] ++ l₂ → cycAdj c.support.tail a b := by
    intro a b hab
    cases l₁ with
    | nil =>
      simp only [List.nil_append, List.cons_append] at hab
      rw [hcons] at hab
      rcases List.cons.inj hab with ⟨rfl, htail⟩
      have hlen : 1 ≤ c.support.tail.length := List.length_pos_of_ne_nil hne_tail
      refine ⟨⟨c.support.tail.length - 1, by omega⟩, ?_, ?_⟩
      · rw [← List.getLast_eq_getElem hne_tail, hlast]
      · have hmod : (c.support.tail.length - 1 + 1) % c.support.tail.length = 0 := by
          rw [Nat.sub_add_cancel hlen, Nat.mod_self]
        have h0 : c.support.tail[(c.support.tail.length - 1 + 1) % c.support.tail.length]'(Nat.mod_lt _ (by omega)) =
            c.support.tail[0]'(by omega) := by congr 1
        rw [h0]
        simp [htail]
    | cons w l₁' =>
      simp only [List.cons_append] at hab
      rw [hcons] at hab
      rcases List.cons.inj hab with ⟨_, htail⟩
      have hj1 : l₁'.length < c.support.tail.length := by rw [htail]; simp
      have hj2 : l₁'.length + 1 < c.support.tail.length := by rw [htail]; simp
      refine ⟨⟨l₁'.length, hj1⟩, ?_, ?_⟩
      · simp [htail, List.append_assoc]
      · simp only [Nat.mod_eq_of_lt hj2]; simp [htail, List.append_assoc]
  rcases hl with hl | hl
  · exact Or.inl (hpair x y hl)
  · exact Or.inr (hpair y x hl)

end OMA.P_opg_chords_H1

open OMA.P_opg_chords_H1 in
theorem OMA.solution : OMA.R_opg_chords_of_longest_cycles_R2_H2_R1_H1_R1.H1 := by
  classical
  intro V ι _ _ G u c cls hc hcls
  -- Let L = c.support.tail (nodup list of all vertices of c)
  let L : List V := c.support.tail
  have hL_nodup : L.Nodup := hc.support_nodup
  have hL_finset : L.toFinset = c.support.toFinset := by
    ext x
    simp only [List.mem_toFinset, L]
    rw [← c.cons_tail_support, List.mem_cons]
    exact ⟨Or.inr, fun h => h.elim (fun h => h ▸ c.end_mem_tail_support hc.not_nil) id⟩
  -- Distinct class labels appearing on the cycle
  let C : Finset ι := c.support.toFinset.image cls
  let m : ℕ := C.card
  have hm : 0 < m :=
    Finset.card_pos.mpr ⟨cls u, Finset.mem_image_of_mem cls (List.mem_toFinset.mpr c.start_mem_support)⟩
  let eC : Fin m ≃ C := (Fintype.equivFinOfCardEq (by simp [m])).symm
  -- For each class i : Fin m, pick a 3-element subset of vertices in that class
  have h3sub : ∀ i : Fin m, ∃ S : Finset V,
      S ⊆ c.support.toFinset.filter (fun y => cls y = (eC i).1) ∧ S.card = 3 := by
    intro i
    obtain ⟨x, hx, hxi⟩ := Finset.mem_image.mp (eC i).2
    have hge := hcls x (List.mem_toFinset.mp hx)
    rw [hxi] at hge
    exact Finset.exists_subset_card_eq hge
  choose sub hsub_le hsub_card using h3sub
  -- Pick a bijection Fin 3 ≃ sub i for each i
  let eSub : ∀ i : Fin m, Fin 3 ≃ sub i := fun i =>
    (Fintype.equivFinOfCardEq (by simp [hsub_card i])).symm
  let U : Finset V := Finset.univ.biUnion sub
  have hsub_disj : Pairwise fun i j : Fin m => Disjoint (sub i) (sub j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have c1 := (Finset.mem_filter.mp (hsub_le i hxi)).2
    have c2 := (Finset.mem_filter.mp (hsub_le j hxj)).2
    exact hij (eC.injective (Subtype.ext (c1.symm.trans c2)))
  have hU_card : U.card = 3 * m := by
    rw [Finset.card_biUnion (fun i _ j _ hij => hsub_disj hij)]
    simp [hsub_card]
    ring
  have hU_sub : U ⊆ L.toFinset := by
    intro x hx
    rw [hL_finset]
    obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp (hsub_le i hxi)).1
  -- Filter L to U: L' is Nodup, has length 3*m, and preserves cyclic adjacency
  let L' : List V := L.filter (fun x => decide (x ∈ U))
  have hL'_nodup : L'.Nodup := hL_nodup.filter _
  have hL'_finset : L'.toFinset = U := by
    ext x
    simp only [L', List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun hx => ⟨List.mem_toFinset.mp (hU_sub hx), hx⟩⟩
  have hL'_len : L'.length = 3 * m := by
    rw [← List.toFinset_card_of_nodup hL'_nodup, hL'_finset, hU_card]
  -- Index L' by Fin (3*m)
  let vert : Fin (3 * m) → V := fun k => L'[k.val]'(by omega)
  have hvert_inj : Function.Injective vert := by
    intro k₁ k₂ h
    have := (List.Nodup.getElem_inj_iff hL'_nodup).mp h
    exact Fin.ext this
  have hvert_mem : ∀ k : Fin (3 * m), vert k ∈ U := by
    intro k
    rw [← hL'_finset, List.mem_toFinset]
    exact List.getElem_mem _
  have hvert_surj : ∀ x ∈ U, ∃ k : Fin (3 * m), vert k = x := by
    intro x hx
    rw [← hL'_finset, List.mem_toFinset] at hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact ⟨⟨j, by omega⟩, rfl⟩
  -- Build permutation σ : Perm (Fin (3*m)) mapping triEquiv m (i, r) to the index of (eSub i r).1
  let fPos : Fin (3 * m) → Fin (3 * m) := fun t =>
    let p := (triEquiv m).symm t
    Classical.choose (hvert_surj (eSub p.1 p.2).1
      (Finset.mem_biUnion.mpr ⟨p.1, Finset.mem_univ _, (eSub p.1 p.2).2⟩))
  have hfPos_spec : ∀ t : Fin (3 * m),
      vert (fPos t) = (eSub ((triEquiv m).symm t).1 ((triEquiv m).symm t).2).1 :=
    fun t => Classical.choose_spec (hvert_surj (eSub ((triEquiv m).symm t).1 ((triEquiv m).symm t).2).1
      (Finset.mem_biUnion.mpr ⟨((triEquiv m).symm t).1, Finset.mem_univ _,
        (eSub ((triEquiv m).symm t).1 ((triEquiv m).symm t).2).2⟩))
  have hfPos_inj : Function.Injective fPos := by
    intro t₁ t₂ h
    have hv : vert (fPos t₁) = vert (fPos t₂) := congrArg vert h
    rw [hfPos_spec t₁, hfPos_spec t₂] at hv
    have hi : ((triEquiv m).symm t₁).1 = ((triEquiv m).symm t₂).1 := by
      by_contra hne
      have hdisj : Disjoint (sub ((triEquiv m).symm t₁).1) (sub ((triEquiv m).symm t₂).1) :=
        hsub_disj hne
      rw [Finset.disjoint_left] at hdisj
      exact hdisj (eSub _ _).2 (hv.symm ▸ (eSub _ _).2)
    have hr : ((triEquiv m).symm t₁).2 = ((triEquiv m).symm t₂).2 := by
      generalize hp1 : (triEquiv m).symm t₁ = p1 at hi hv
      generalize hp2 : (triEquiv m).symm t₂ = p2 at hi hv
      rcases p1 with ⟨i1, r1⟩
      rcases p2 with ⟨i2, r2⟩
      dsimp only at hi hv
      subst hi
      exact (eSub i1).injective (Subtype.ext hv)
    exact (triEquiv m).symm.injective (Prod.ext hi hr)
  let σ : Equiv.Perm (Fin (3 * m)) :=
    Equiv.ofBijective fPos (Finite.injective_iff_bijective.mp hfPos_inj)
  have hT_vert : ∀ i : Fin m, ∀ r : Fin 3, vert (T σ i r) = (eSub i r).1 := by
    intro i r
    simp only [T, σ, Equiv.ofBijective_apply]
    have hspec := hfPos_spec (triEquiv m (i, r))
    rw [Equiv.symm_apply_apply] at hspec
    exact hspec
  -- Obtain a proper 3-coloring of C_{3m} + m K_3!
  obtain ⟨col, hcol_cyc, hcol_tri⟩ := exists_proper_three_coloring hm σ
  -- Take A = {vert k | col k = 0}
  let A : Finset V := (Finset.univ.filter fun k : Fin (3 * m) => col k = 0).image vert
  refine ⟨A, ?_, ?_, ?_⟩
  · -- 1. Every a ∈ A lies in c.support
    intro a ha
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ha
    exact List.mem_toFinset.mp (hL_finset ▸ hU_sub (hvert_mem k))
  · -- 2. Every x ∈ c.support has a unique representative a ∈ A with cls a = cls x
    intro x hx
    have hxC : cls x ∈ C := Finset.mem_image_of_mem cls (List.mem_toFinset.mpr hx)
    let i : Fin m := eC.symm ⟨cls x, hxC⟩
    -- On triple i, r ↦ col (T σ i r) is injective Fin 3 → Fin 3, hence surjective!
    have hinj_i : Function.Injective (fun r : Fin 3 => col (T σ i r)) := by
      intro r₁ r₂ h
      by_contra hne
      exact hcol_tri i r₁ r₂ hne h
    have hsurj_i : Function.Surjective (fun r : Fin 3 => col (T σ i r)) :=
      (Finite.injective_iff_surjective).mp hinj_i
    obtain ⟨r₀, hr₀⟩ := hsurj_i 0
    refine ⟨vert (T σ i r₀), ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨T σ i r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀⟩, rfl⟩
    · rw [hT_vert]
      have hmem := hsub_le i (eSub i r₀).2
      have hci := (Finset.mem_filter.mp hmem).2
      have : (eC i).1 = cls x := congrArg Subtype.val (eC.apply_symm_apply ⟨cls x, hxC⟩)
      exact hci.trans this
    · rintro a ⟨haA, hca⟩
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp haA
      have hk0 : col k = 0 := (Finset.mem_filter.mp hk).2
      have hkd : vert k = vert (T σ (decode σ k).1 (decode σ k).2) := by rw [T_decode]
      rw [hkd, hT_vert] at hca
      have hci := (Finset.mem_filter.mp (hsub_le (decode σ k).1 (eSub (decode σ k).1 (decode σ k).2).2)).2
      have heq_i : (decode σ k).1 = i := by
        apply eC.injective
        apply Subtype.ext
        have : (eC i).1 = cls x := congrArg Subtype.val (eC.apply_symm_apply ⟨cls x, hxC⟩)
        exact hci.symm.trans (hca.trans this.symm)
      have heq_r : (decode σ k).2 = r₀ := by
        apply hinj_i
        have hk' : T σ i (decode σ k).2 = k := by rw [← heq_i, T_decode]
        dsimp only
        rw [hk', hk0]
        exact hr₀.symm
      have hk_eq : k = T σ i r₀ := by rw [← heq_i, ← heq_r, T_decode]
      rw [hk_eq]
  · -- 3. A is independent in c.toSubgraph
    intro x y hxy hxA hyA
    obtain ⟨kx, hkx, rfl⟩ := Finset.mem_image.mp hxA
    obtain ⟨ky, hky, rfl⟩ := Finset.mem_image.mp hyA
    have hkx0 : col kx = 0 := (Finset.mem_filter.mp hkx).2
    have hky0 : col ky = 0 := (Finset.mem_filter.mp hky).2
    have hne_xy : vert kx ≠ vert ky := hxy.ne
    have hcadj := cycle_adj_imp_cycAdj_tail c hc hxy
    have hfilt : cycAdj L' (vert kx) (vert ky) ∨ cycAdj L' (vert ky) (vert kx) := by
      rcases hcadj with h | h
      · exact Or.inl (cycAdj_filter L _ hne_xy h
          (decide_eq_true (hvert_mem kx)) (decide_eq_true (hvert_mem ky)))
      · exact Or.inr (cycAdj_filter L _ hne_xy.symm h
          (decide_eq_true (hvert_mem ky)) (decide_eq_true (hvert_mem kx)))
    have hnext_eq : ∀ a b : Fin (3 * m), cycAdj L' (vert a) (vert b) → b = nextFin (by omega) a := by
      intro a b ⟨⟨j, hj⟩, hja, hjb⟩
      have ha : j = a.val := (List.Nodup.getElem_inj_iff hL'_nodup).mp hja
      have hb : (j + 1) % L'.length = b.val := (List.Nodup.getElem_inj_iff hL'_nodup).mp hjb
      ext
      simp only [nextFin, ← hb, ha, hL'_len]
    rcases hfilt with h | h
    · have hEq := hnext_eq kx ky h
      rw [hEq] at hky0
      exact hcol_cyc kx (hkx0.trans hky0.symm)
    · have hEq := hnext_eq ky kx h
      rw [hEq] at hkx0
      exact hcol_cyc ky (hky0.trans hkx0.symm)
