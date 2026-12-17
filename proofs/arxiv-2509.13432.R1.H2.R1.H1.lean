import OMAReductions.R_arxiv_2509_13432_R1_H2_R1
import Mathlib

namespace OMA.R_arxiv_2509_13432_R1_H2_R1

/-- A bijection which fixes or advances each point on a single cycle makes the
same choice throughout that cycle. -/
private theorem fixes_or_advances_cycle {V : Type*} (U p : Equiv.Perm V)
    (orbit : ∀ v w : V, ∃ k : ℕ, (U ^ k) v = w)
    (choice : ∀ v, p v = v ∨ p v = U v) :
    (∀ v, p v = v) ∨ ∀ v, p v = U v := by
  classical
  by_cases fixed : ∀ v, p v = v
  · exact Or.inl fixed
  · right
    obtain ⟨b, hb⟩ := Classical.not_forall.mp fixed
    have start : p b = U b ∧ p b ≠ b := ⟨(choice b).resolve_left hb, hb⟩
    have advance (v : V) (hv : p v = U v ∧ p v ≠ v) :
        p (U v) = U (U v) ∧ p (U v) ≠ U v := by
      have hn : p (U v) ≠ U v := by
        intro he
        have h : v = U v := p.injective (hv.1.trans he.symm)
        exact hv.2 (hv.1.trans h.symm)
      exact ⟨(choice (U v)).resolve_left hn, hn⟩
    have all_steps (k : ℕ) :
        p ((U ^ k) b) = U ((U ^ k) b) ∧ p ((U ^ k) b) ≠ (U ^ k) b := by
      induction k with
      | zero => simpa using start
      | succ k ih =>
        simpa only [pow_succ', Equiv.Perm.mul_apply] using advance ((U ^ k) b) ih
    intro w
    obtain ⟨k, hk⟩ := orbit b w
    rw [← hk]
    exact (all_steps k).1

/-- On one alternating cycle an automorphism preserves both directed matchings
or exchanges them globally. -/
theorem global_color_of_single_orbit {V : Type*} (E : V → V → Prop)
    (F : Fin 2 → Equiv.Perm V) (valid : ∀ v i, E v (F i v))
    (cover : ∀ v w, E v w → ∃! i, F i v = w)
    (orbit : ∀ v w : V, ∃ k : ℕ, (((F 0)⁻¹ * F 1) ^ k) v = w)
    (r : Equiv.Perm V) (aut : ∀ v w, E (r v) (r w) ↔ E v w) :
    (Commute r (F 0) ∧ Commute r (F 1)) ∨
      (r * F 0 = F 1 * r ∧ r * F 1 = F 0 * r) := by
  let U : Equiv.Perm V := (F 0)⁻¹ * F 1
  let p : Equiv.Perm V := (F 0)⁻¹ * r * F 0 * r⁻¹
  have hU (v : V) : F 0 (U v) = F 1 v := (F 0).apply_symm_apply (F 1 v)
  have hpr (v : V) : F 0 (p (r v)) = r (F 0 v) := by
    change F 0 ((F 0).symm (r (F 0 (r.symm (r v))))) = r (F 0 v)
    rw [r.symm_apply_apply, (F 0).apply_symm_apply]
  have distinct (v : V) : F 0 v ≠ F 1 v := by
    intro he
    obtain ⟨i, _, hu⟩ := cover v (F 0 v) (valid v 0)
    exact (by decide : (0 : Fin 2) ≠ 1) ((hu 0 rfl).trans (hu 1 he.symm).symm)
  have local_color (j : Fin 2) (v : V) :
      r (F j v) = F 0 (r v) ∨ r (F j v) = F 1 (r v) := by
    obtain ⟨i, hi, _⟩ := cover (r v) (r (F j v)) ((aut v (F j v)).mpr (valid v j))
    fin_cases i
    · exact Or.inl hi.symm
    · exact Or.inr hi.symm
  have choice (w : V) : p w = w ∨ p w = U w := by
    obtain ⟨v, rfl⟩ := r.surjective w
    rcases local_color 0 v with h | h
    · exact Or.inl ((F 0).injective ((hpr v).trans h))
    · exact Or.inr ((F 0).injective (((hpr v).trans h).trans (hU (r v)).symm))
  rcases fixes_or_advances_cycle U p orbit choice with fixed | advances
  · have h0 (v : V) : r (F 0 v) = F 0 (r v) :=
      (hpr v).symm.trans (congrArg (F 0) (fixed (r v)))
    have h1 (v : V) : r (F 1 v) = F 1 (r v) :=
      (local_color 1 v).resolve_left (fun h => distinct v (r.injective ((h0 v).trans h.symm)))
    exact Or.inl ⟨Equiv.ext h0, Equiv.ext h1⟩
  · have h0 (v : V) : r (F 0 v) = F 1 (r v) :=
      ((hpr v).symm.trans (congrArg (F 0) (advances (r v)))).trans (hU (r v))
    have h1 (v : V) : r (F 1 v) = F 0 (r v) :=
      (local_color 1 v).resolve_right (fun h => distinct v (r.injective ((h0 v).trans h.symm)))
    exact Or.inr ⟨Equiv.ext h0, Equiv.ext h1⟩

end OMA.R_arxiv_2509_13432_R1_H2_R1

namespace OMA.R_arxiv_2509_13432_R1_H2_R1

private theorem swap_has_fixed_of_cycle {V : Type*}
    (A B : Equiv.Perm V) (b : V)
    (hcycle : ∀ w : V, ∃ k : ℕ, ((A⁻¹ * B) ^ k) b = w) {s : Equiv.Perm V}
    (hsA : SemiconjBy s A B) (hsB : SemiconjBy s B A) :
    ∃ x : V, s x = x := by
  let U : Equiv.Perm V := A⁻¹ * B
  have hsU : SemiconjBy s U U⁻¹ := by
    change SemiconjBy s (A⁻¹ * B) ((A⁻¹ * B)⁻¹)
    simpa only [mul_inv_rev, inv_inv] using hsA.inv_right.mul_right hsB
  have hreflect (j : ℕ) : s ((U ^ j) b) = ((U⁻¹) ^ j) (s b) :=
    congrArg (fun p : Equiv.Perm V => p b) (hsU.pow_right j).eq
  have hcancel (i j : ℕ) :
      ((U⁻¹) ^ i) ((U ^ (i + j)) b) = (U ^ j) b := by
    have hproduct : (U⁻¹) ^ i * U ^ (i + j) = U ^ j := by
      rw [pow_add U i j, inv_pow, ← mul_assoc, inv_mul_cancel, one_mul]
    exact congrArg (fun p : Equiv.Perm V => p b) hproduct
  obtain ⟨k, hk⟩ := hcycle (s b)
  change (U ^ k) b = s b at hk
  let j := k / 2
  have hparity : k = j + j ∨ k = (j + 1) + j := by
    dsimp [j]
    omega
  rcases hparity with heven | hodd
  · rw [heven] at hk
    exact ⟨(U ^ j) b, by rw [hreflect j, ← hk]; exact hcancel j j⟩
  · rw [hodd] at hk
    have hmid : s ((U ^ (j + 1)) b) = (U ^ j) b := by
      rw [hreflect (j + 1), ← hk]
      exact hcancel (j + 1) j
    have hnext : U ((U ^ j) b) = (U ^ (j + 1)) b :=
      congrArg (fun p : Equiv.Perm V => p b) (pow_succ' U j).symm
    have hAU : A * U = B := by simp [U]
    refine ⟨A ((U ^ (j + 1)) b), ?_⟩
    calc
      s (A ((U ^ (j + 1)) b)) = B (s ((U ^ (j + 1)) b)) :=
        congrArg (fun p : Equiv.Perm V => p ((U ^ (j + 1)) b)) hsA.eq
      _ = B ((U ^ j) b) := congrArg B hmid
      _ = A ((U ^ (j + 1)) b) := by
        rw [← hnext]
        exact congrArg (fun p : Equiv.Perm V => p ((U ^ j) b)) hAU.symm

/-- If the relative permutation has one orbit, transitivity by maps preserving or swapping the
two colors already gives transitivity by maps preserving both. -/
theorem centralizer_transitive_of_swaps_of_cycle {V : Type*}
    (A B : Equiv.Perm V) (b : V)
    (hcycle : ∀ w : V, ∃ k : ℕ, ((A⁻¹ * B) ^ k) b = w)
    (htrans : ∀ v w : V, ∃ g : Equiv.Perm V, g v = w ∧
      ((Commute g A ∧ Commute g B) ∨ (g * A = B * g ∧ g * B = A * g))) :
    ∀ w : V, ∃ g : Equiv.Perm V, g b = w ∧ Commute g A ∧ Commute g B := by
  intro w
  obtain ⟨g, hgw, hcol⟩ := htrans b w
  rcases hcol with hcomm | ⟨hgA, hgB⟩
  · exact ⟨g, hgw, hcomm⟩
  · have hgAB : SemiconjBy g A B := hgA
    have hgBA : SemiconjBy g B A := hgB
    obtain ⟨x, hx⟩ := swap_has_fixed_of_cycle A B b hcycle hgAB hgBA
    obtain ⟨h, hhb, hhcol⟩ := htrans x b
    let c : Equiv.Perm V := h * g * h⁻¹
    have hcfix : c b = b := by
      have hinv : h⁻¹ b = x := by
        rw [← hhb]
        exact h.symm_apply_apply x
      change h (g (h⁻¹ b)) = b
      rw [hinv, hx, hhb]
    have hcswap : SemiconjBy c A B ∧ SemiconjBy c B A := by
      rcases hhcol with ⟨hhA, hhB⟩ | ⟨hhA, hhB⟩
      · have hhAA : SemiconjBy h A A := hhA
        have hhBB : SemiconjBy h B B := hhB
        exact ⟨(hhBB.mul_left hgAB).mul_left hhAA.inv_symm_left,
          (hhAA.mul_left hgBA).mul_left hhBB.inv_symm_left⟩
      · have hhAB : SemiconjBy h A B := hhA
        have hhBA : SemiconjBy h B A := hhB
        exact ⟨(hhAB.mul_left hgBA).mul_left hhBA.inv_symm_left,
          (hhBA.mul_left hgAB).mul_left hhAB.inv_symm_left⟩
    refine ⟨g * c, ?_, hgBA.mul_left hcswap.1, hgAB.mul_left hcswap.2⟩
    change g (c b) = w
    rw [hcfix, hgw]

end OMA.R_arxiv_2509_13432_R1_H2_R1

namespace OMA.R_arxiv_2509_13432_R1_H2_R1

/-- A power chosen at one base point determines the first matching on the
entire orbit of its common centralizer with the second matching. -/
theorem first_matching_pow_of_transitive_centralizer {V : Type*}
    (F : Fin 2 → Equiv.Perm V) (b : V)
    (horbit : ∀ w : V, ∃ k : ℕ, (((F 0)⁻¹ * F 1) ^ k) b = w)
    (hcentral : ∀ w : V, ∃ g : Equiv.Perm V,
      g b = w ∧ ∀ i : Fin 2, Commute g (F i)) :
    ∃ k : ℕ, F 0 = ((F 0)⁻¹ * F 1) ^ k := by
  let U : Equiv.Perm V := (F 0)⁻¹ * F 1
  obtain ⟨k, hk⟩ := horbit (F 0 b)
  change (U ^ k) b = F 0 b at hk
  refine ⟨k, ?_⟩
  apply Equiv.ext
  intro w
  obtain ⟨g, hgw, hg⟩ := hcentral w
  have hgU : Commute g U := (hg 0).inv_right.mul_right (hg 1)
  rw [← hgw]
  calc
    F 0 (g b) = g (F 0 b) :=
      congrArg (fun p : Equiv.Perm V => p b) (hg 0).eq.symm
    _ = g ((U ^ k) b) := congrArg g hk.symm
    _ = (U ^ k) (g b) :=
      congrArg (fun p : Equiv.Perm V => p b) (hgU.pow_right k).eq

end OMA.R_arxiv_2509_13432_R1_H2_R1

namespace OMA.R_arxiv_2509_13432_R1_H2_R1

private theorem cycle_period_pos {V : Type*} [Finite V] (U : Equiv.Perm V) (x : V) :
    0 < Function.minimalPeriod U x :=
  Function.minimalPeriod_pos_of_mem_periodicPts (U.injective.mem_periodicPts x)

private theorem cycle_iterate {V : Type*} (U : Equiv.Perm V) (x : V) (n : ℕ) :
    U.SameCycle x ((U : V → V)^[n] x) := by
  refine ⟨(n : ℤ), ?_⟩
  rw [zpow_natCast, Equiv.Perm.coe_pow]

/-- The orbit of an anchor is enumerated by the iterates below its minimal period. -/
noncomputable def cycleFin {V : Type*} [Finite V] (U : Equiv.Perm V) (x : V) :
    Fin (Function.minimalPeriod U x) ≃ {y // U.SameCycle x y} := by
  refine Equiv.ofBijective (fun i => ⟨(U : V → V)^[i.val] x, cycle_iterate U x i.val⟩) ?_
  constructor
  · intro i j h
    apply Fin.ext
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt).mp
      (congrArg Subtype.val h)
  · intro y
    obtain ⟨n, hn⟩ := y.property.exists_nat_pow_eq
    refine ⟨⟨n % Function.minimalPeriod U x, Nat.mod_lt _ (cycle_period_pos U x)⟩,
      Subtype.ext ?_⟩
    change (U : V → V)^[n % Function.minimalPeriod U x] x = y.val
    rw [Function.iterate_mod_minimalPeriod_eq]
    simpa only [Equiv.Perm.coe_pow] using hn

theorem cycleFin_apply_val {V : Type*} [Finite V] (U : Equiv.Perm V) (x : V)
    (i : Fin (Function.minimalPeriod U x)) :
    (cycleFin U x i).val = (U : V → V)^[i.val] x := rfl

theorem cycleFin_apply_succ {V : Type*} [Finite V] (U : Equiv.Perm V) (x : V)
    (i : Fin (Function.minimalPeriod U x)) :
    (cycleFin U x
      ⟨(i.val + 1) % Function.minimalPeriod U x, Nat.mod_lt _ (cycle_period_pos U x)⟩).val =
      U (cycleFin U x i).val := by
  simp only [cycleFin_apply_val, Function.iterate_mod_minimalPeriod_eq,
    Function.iterate_succ_apply']

private theorem cycle_period_preserved {V : Type*} [Finite V] (U A : Equiv.Perm V)
    (hA : ∀ v w, U.SameCycle v w ↔ U.SameCycle (A v) (A w)) (x : V) :
    Function.minimalPeriod U (A x) = Function.minimalPeriod U x := by
  have e := (cycleFin U (A x)).trans
    ((A.subtypeEquiv (hA x)).symm.trans (cycleFin U x).symm)
  simpa only [Fintype.card_fin] using Fintype.card_congr e

private theorem iterate_zmod_succ {V : Type*} (f : V → V) (x : V)
    (k : ℕ) [NeZero k] (hk : Function.minimalPeriod f x = k) (i : ZMod k) :
    f^[(i + 1).val] x = f (f^[i.val] x) := by
  have hcast : ((i.val + 1 : ℕ) : ZMod k) = i + 1 := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  have hval : (i + 1).val = (i.val + 1) % k := by
    rw [← hcast, ZMod.val_natCast]
  rw [hval]
  calc
    f^[(i.val + 1) % k] x = f^[i.val + 1] x := by
      simpa only [hk] using
        (Function.iterate_mod_minimalPeriod_eq (f := f) (x := x) (n := i.val + 1))
    _ = f (f^[i.val] x) := Function.iterate_succ_apply' f i.val x

private theorem zmod_iterates_bijective {V : Type*} (f : V → V) (x : V)
    (k : ℕ) [NeZero k] (hk : Function.minimalPeriod f x = k)
    (htrans : ∀ y, ∃ n : ℕ, f^[n] x = y) :
    Function.Bijective (fun i : ZMod k => f^[i.val] x) := by
  constructor
  · intro i j hij
    apply ZMod.val_injective k
    have hi : i.val < Function.minimalPeriod f x := by
      rw [hk]
      exact ZMod.val_lt i
    have hj : j.val < Function.minimalPeriod f x := by
      rw [hk]
      exact ZMod.val_lt j
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).mp hij
  · intro y
    obtain ⟨n, hn⟩ := htrans y
    refine ⟨(n : ZMod k), ?_⟩
    change f^[(n : ZMod k).val] x = y
    rw [ZMod.val_natCast]
    calc
      f^[n % k] x = f^[n] x := by
        simpa only [hk] using (Function.iterate_mod_minimalPeriod_eq (f := f) (x := x) (n := n))
      _ = y := hn

theorem singleOrbitChart {V : Type*} [Finite V] (U : Equiv.Perm V) (x : V)
    (hfree : U x ≠ x) (hall : ∀ v, U.SameCycle x v) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ e : V ≃ ZMod m, ∀ v, e (U v) = e v + 1 := by
  let m := Function.minimalPeriod U x
  have hpos : 0 < m := cycle_period_pos U x
  have hone : m ≠ 1 := fun h =>
    hfree (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h)
  letI : NeZero m := ⟨ne_of_gt hpos⟩
  have hf : ∀ v, ∃ i : ℕ, (U : V → V)^[i] x = v := by
    intro v
    simpa only [← Equiv.Perm.coe_pow] using (hall v).exists_nat_pow_eq
  let toV : ZMod m ≃ V :=
    Equiv.ofBijective _ (zmod_iterates_bijective (U : V → V) x m rfl hf)
  refine ⟨m, by omega, toV.symm, ?_⟩
  intro v
  apply toV.injective
  rw [Equiv.apply_symm_apply]
  change U v = (U : V → V)^[(toV.symm v + 1).val] x
  rw [iterate_zmod_succ (U : V → V) x m rfl]
  exact congrArg U (toV.apply_symm_apply v).symm

/-- Coordinates for a finite set with several cycles of `U`, cyclically permuted by `A`. -/
theorem orbitChart {V : Type*} [Finite V] (U A : Equiv.Perm V) (x : V)
    (hA : ∀ v w, U.SameCycle v w ↔ U.SameCycle (A v) (A w))
    (htrans : ∀ v, ∃ i : ℕ, U.SameCycle ((A : V → V)^[i] x) v)
    (hfree : U x ≠ x) (hmulti : ∃ v, ¬ U.SameCycle x v) :
    ∃ d m : ℕ, 2 ≤ d ∧ 2 ≤ m ∧ ∃ e : V ≃ ZMod d × ZMod m,
      (∀ v, e (U v) = ((e v).1, (e v).2 + 1)) ∧
      ∀ v, (e (A v)).1 = (e v).1 + 1 := by
  let S := Equiv.Perm.SameCycle.setoid U
  let Q := Quotient S
  let q : V → Q := Quotient.mk S
  let aq : Q → Q := Quotient.map (sa := S) (sb := S) A (fun {v w} h => (hA v w).mp h)
  have hqA (v : V) : aq (q v) = q (A v) := rfl
  have hq_eq (v w : V) : q v = q w ↔ U.SameCycle v w := by
    change Quotient.mk S v = Quotient.mk S w ↔ S.r v w
    exact ⟨Quotient.exact (s := S), Quotient.sound (s := S)⟩
  have haq : Function.Injective aq := by
    intro v w
    refine Quotient.inductionOn₂ v w ?_
    intro v w h
    exact (hq_eq v w).mpr ((hA v w).mpr ((hq_eq (A v) (A w)).mp h))
  have hqIter (i : ℕ) (v : V) : q ((A : V → V)^[i] v) = aq^[i] (q v) := by
    have h : Function.Semiconj q (A : V → V) aq := fun w => (hqA w).symm
    exact h.iterate_right i v
  have hqU (j : ℕ) (v : V) : q ((U : V → V)^[j] v) = q v :=
    ((hq_eq v _).mpr (cycle_iterate U v j)).symm
  let d := Function.minimalPeriod aq (q x)
  let m := Function.minimalPeriod U x
  have hdpos : 0 < d :=
    Function.minimalPeriod_pos_of_mem_periodicPts (haq.mem_periodicPts (q x))
  have hmpos : 0 < m := cycle_period_pos U x
  have hdone : d ≠ 1 := by
    intro h
    have hfix : aq (q x) = q x := Function.minimalPeriod_eq_one_iff_isFixedPt.mp h
    obtain ⟨v, hv⟩ := hmulti
    obtain ⟨i, hi⟩ := htrans v
    apply hv
    exact (hq_eq x v).mp
      ((Function.iterate_fixed hfix i).symm.trans
        ((hqIter i x).symm.trans ((hq_eq _ v).mpr hi)))
  have hmone : m ≠ 1 := fun h =>
    hfree (Function.minimalPeriod_eq_one_iff_isFixedPt.mp h)
  letI : NeZero d := ⟨ne_of_gt hdpos⟩
  letI : NeZero m := ⟨ne_of_gt hmpos⟩
  have hPeriod (i : ℕ) : Function.minimalPeriod U ((A : V → V)^[i] x) = m := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Function.iterate_succ_apply', cycle_period_preserved U A hA, ih]
  let toQ : ZMod d → Q := fun i => aq^[i.val] (q x)
  have hQ : Function.Bijective toQ := by
    apply zmod_iterates_bijective aq (q x) d rfl
    intro w
    refine Quotient.inductionOn w ?_
    intro v
    obtain ⟨i, hi⟩ := htrans v
    exact ⟨i, (hqIter i x).symm.trans ((hq_eq _ v).mpr hi)⟩
  let toV : ZMod d × ZMod m → V := fun p =>
    (U : V → V)^[p.2.val] ((A : V → V)^[p.1.val] x)
  have hproject (p : ZMod d × ZMod m) : q (toV p) = toQ p.1 := by
    change q ((U : V → V)^[p.2.val] ((A : V → V)^[p.1.val] x)) = aq^[p.1.val] (q x)
    rw [hqU, hqIter]
  have hinj : Function.Injective toV := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have hi : i = i' := hQ.injective (by simpa only [hproject] using congrArg q h)
    subst i'
    apply congrArg (fun t : ZMod m => (i, t))
    apply ZMod.val_injective m
    have hj : j.val < Function.minimalPeriod U ((A : V → V)^[i.val] x) := by
      rw [hPeriod]
      exact ZMod.val_lt j
    have hj' : j'.val < Function.minimalPeriod U ((A : V → V)^[i.val] x) := by
      rw [hPeriod]
      exact ZMod.val_lt j'
    exact (Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hj hj').mp h
  have hsurj : Function.Surjective toV := by
    intro v
    obtain ⟨i, hi⟩ := hQ.surjective (q v)
    have hc : U.SameCycle ((A : V → V)^[i.val] x) v :=
      (hq_eq _ v).mp ((hqIter i.val x).trans hi)
    obtain ⟨j, hj⟩ := hc.exists_nat_pow_eq
    refine ⟨(i, (j : ZMod m)), ?_⟩
    change (U : V → V)^[(j : ZMod m).val] ((A : V → V)^[i.val] x) = v
    rw [ZMod.val_natCast]
    have hmod := Function.iterate_mod_minimalPeriod_eq
      (f := (U : V → V)) (x := (A : V → V)^[i.val] x) (n := j)
    rw [hPeriod] at hmod
    rw [hmod]
    simpa only [Equiv.Perm.coe_pow] using hj
  let e : V ≃ ZMod d × ZMod m := (Equiv.ofBijective toV ⟨hinj, hsurj⟩).symm
  have hE (v : V) : toV (e v) = v := e.symm_apply_apply v
  have hev (v : V) : toQ (e v).1 = q v := (hproject (e v)).symm.trans (congrArg q (hE v))
  refine ⟨d, m, by omega, by omega, e, ?_, ?_⟩
  · intro v
    apply e.symm.injective
    change toV (e (U v)) = toV ((e v).1, (e v).2 + 1)
    rw [hE]
    calc
      U v = U (toV (e v)) := congrArg U (hE v).symm
      _ = toV ((e v).1, (e v).2 + 1) :=
        (iterate_zmod_succ (U : V → V) ((A : V → V)^[(e v).1.val] x)
          m (hPeriod (e v).1.val) (e v).2).symm
  · intro v
    apply hQ.injective
    calc
      toQ (e (A v)).1 = q (A v) := hev (A v)
      _ = aq (q v) := (hqA v).symm
      _ = aq (toQ (e v).1) := congrArg aq (hev v).symm
      _ = toQ ((e v).1 + 1) := (iterate_zmod_succ aq (q x) d rfl (e v).1).symm

end OMA.R_arxiv_2509_13432_R1_H2_R1

namespace FaberAlternating

private theorem transport {V W : Type*} (f : V → W) {R : V → V → Prop}
    {S : W → W → Prop} (h : ∀ a b, R a b → S (f a) (f b)) {x y : V}
    (hxy : Relation.EqvGen R x y) : Relation.EqvGen S (f x) (f y) := by
  induction hxy with
  | rel a b hab => exact Relation.EqvGen.rel _ _ (h a b hab)
  | refl a => exact Relation.EqvGen.refl _
  | symm a b _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans a b c _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂

/-- Two source vertices share an out-neighbour precisely when their images
under the first matching share an in-neighbour. -/
theorem common_source_target {V : Type*} (A B : Equiv.Perm V) (E : V → V → Prop)
    (he : ∀ x y, E x y ↔ A x = y ∨ B x = y) (x y : V) :
    (∃ z, E x z ∧ E y z) ↔ ∃ z, E z (A x) ∧ E z (A y) := by
  constructor
  · rintro ⟨z, hx, hy⟩
    rcases (he _ _).mp hx with hax | hbx <;> rcases (he _ _).mp hy with hay | hby
    · have hxy := A.injective (hax.trans hay.symm)
      subst y
      exact ⟨x, (he _ _).mpr (Or.inl rfl), (he _ _).mpr (Or.inl rfl)⟩
    · exact ⟨y, (he _ _).mpr (Or.inr (hby.trans hax.symm)), (he _ _).mpr (Or.inl rfl)⟩
    · exact ⟨x, (he _ _).mpr (Or.inl rfl), (he _ _).mpr (Or.inr (hbx.trans hay.symm))⟩
    · have hxy := B.injective (hbx.trans hby.symm)
      subst y
      exact ⟨x, (he _ _).mpr (Or.inl rfl), (he _ _).mpr (Or.inl rfl)⟩
  · rintro ⟨z, hx, hy⟩
    rcases (he _ _).mp hx with hax | hbx <;> rcases (he _ _).mp hy with hay | hby
    · have hxy := A.injective (hax.symm.trans hay)
      subst y
      exact ⟨A x, (he _ _).mpr (Or.inl rfl), (he _ _).mpr (Or.inl rfl)⟩
    · have hzx := A.injective hax
      subst z
      exact ⟨A y, (he _ _).mpr (Or.inr hby), (he _ _).mpr (Or.inl rfl)⟩
    · have hzy := A.injective hay
      subst z
      exact ⟨A x, (he _ _).mpr (Or.inl rfl), (he _ _).mpr (Or.inr hbx)⟩
    · have hxy := A.injective (hbx.symm.trans hby)
      subst y
      exact ⟨A x, (he _ _).mpr (Or.inl rfl), (he _ _).mpr (Or.inl rfl)⟩

-- Adapted equivalence-relation induction from:
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/df2f84311089e48341b6b83fdcdb3197eba3479e/proofs/mo-254756.lean#L147-L159 (via LTS Wiki)
theorem source_component_iff_cycle {V : Type*} [Finite V] (A B : Equiv.Perm V)
    (E : V → V → Prop) (he : ∀ x y, E x y ↔ A x = y ∨ B x = y) (x y : V) :
    Relation.EqvGen (fun a b => ∃ z, E a z ∧ E b z) x y ↔ (A⁻¹ * B).SameCycle x y := by
  let U := A⁻¹ * B
  change _ ↔ U.SameCycle x y
  have hau (a : V) : A (U a) = B a := by simp [U, Equiv.Perm.mul_apply]
  have next (a : V) : U.SameCycle a (U a) :=
    Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl U a)
  constructor
  · intro h
    induction h with
    | rel a b h =>
      obtain ⟨z, ha, hb⟩ := h
      rcases (he _ _).mp ha with ha | ha <;> rcases (he _ _).mp hb with hb | hb
      · have hab := A.injective (ha.trans hb.symm)
        subst b
        exact Equiv.Perm.SameCycle.refl U _
      · have ht : U b = a := A.injective ((hau b).trans (hb.trans ha.symm))
        exact ht ▸ (next b).symm
      · have ht : U a = b := A.injective ((hau a).trans (ha.trans hb.symm))
        exact ht ▸ next a
      · have hab := B.injective (ha.trans hb.symm)
        subst b
        exact Equiv.Perm.SameCycle.refl U _
    | refl a => exact Equiv.Perm.SameCycle.refl U a
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction k with
    | zero => simpa only [pow_zero, Equiv.Perm.one_apply] using
        (Relation.EqvGen.refl x : Relation.EqvGen (fun a b => ∃ z, E a z ∧ E b z) x x)
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      apply Relation.EqvGen.trans _ _ _ ih
      apply Relation.EqvGen.rel
      exact ⟨B ((U ^ k) x), (he _ _).mpr (Or.inr rfl), (he _ _).mpr (Or.inl (hau _))⟩

theorem aligned_cycle {V : Type*} [Finite V] (A B : Equiv.Perm V) (E : V → V → Prop)
    (he : ∀ x y, E x y ↔ A x = y ∨ B x = y)
    (same : ∀ x y, Relation.EqvGen (fun a b => ∃ z, E a z ∧ E b z) x y ↔
      Relation.EqvGen (fun a b => ∃ z, E z a ∧ E z b) x y) (x y : V) :
    (A⁻¹ * B).SameCycle x y ↔ (A⁻¹ * B).SameCycle (A x) (A y) := by
  rw [← source_component_iff_cycle A B E he x y,
    ← source_component_iff_cycle A B E he (A x) (A y), same (A x) (A y)]
  constructor
  · exact transport A (fun a b => (common_source_target A B E he a b).mp)
  · intro h
    have hback (a b : V) (hab : ∃ z, E z a ∧ E z b) :
        ∃ z, E (A.symm a) z ∧ E (A.symm b) z :=
      (common_source_target A B E he (A.symm a) (A.symm b)).mpr (by simpa using hab)
    simpa using transport A.symm hback h

theorem reach_classes {V : Type*} [Finite V] (A B : Equiv.Perm V) (E : V → V → Prop)
    (he : ∀ x y, E x y ↔ A x = y ∨ B x = y)
    (same : ∀ x y, Relation.EqvGen (fun a b => ∃ z, E a z ∧ E b z) x y ↔
      Relation.EqvGen (fun a b => ∃ z, E z a ∧ E z b) x y)
    (hconn : ∀ x y, Relation.ReflTransGen E x y) (x v : V) :
    ∃ i : ℕ, (A⁻¹ * B).SameCycle ((A : V → V)^[i] x) v := by
  let U := A⁻¹ * B
  have halign := aligned_cycle A B E he same
  have step (a : V) : U.SameCycle (A a) (B a) := by
    have h : U.SameCycle a (U a) :=
      Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.SameCycle.refl U a)
    have h' := (halign a (U a)).mp h
    have hprod : A (U a) = B a := by simp [U, Equiv.Perm.mul_apply]
    rwa [hprod] at h'
  induction hconn x v with
  | refl => exact ⟨0, Equiv.Perm.SameCycle.refl U x⟩
  | tail hpath hedge ih =>
    obtain ⟨i, hi⟩ := ih
    refine ⟨i+1, ?_⟩
    rw [Function.iterate_succ_apply']
    have hnext := (halign _ _).mp hi
    rcases (he _ _).mp hedge with h | h
    · simpa only [← h] using hnext
    · simpa only [← h] using hnext.trans (step _)

end FaberAlternating

namespace OMA.R_arxiv_2509_13432_R1_H2_R1

open OMA.S_arxiv_2509_13432

-- Factorization of the directed edges into two perfect matchings by @lennyRug.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5cf3f43c6edd1300ce6fa6d34114a584608bcfed/proofs/arxiv-2509.13432.R2.H1.lean#L17-L150 (via LTS Wiki)
private theorem factor_for_aligned (n : ℕ) (hn : 0 < n) (edge : Fin n → Fin n → Prop)
    (hvt : vertexTransitive edge) (hout : ∀ v, {u | edge v u}.ncard = 2) :
    ∃ F : Fin 2 → Equiv.Perm (Fin n),
      (∀ v i, edge v (F i v)) ∧ (∀ v u, edge v u → ∃! i, F i v = u) := by
  classical
  have hNcard : ∀ v, ((Finset.univ : Finset (Fin n)).bipartiteAbove edge v).card = 2 := by
    intro v
    rw [← hout v, ← Set.ncard_coe_finset]
    congr 1
    ext u
    simp [Finset.mem_bipartiteAbove]
  have hIconst : ∀ x y, ((Finset.univ : Finset (Fin n)).bipartiteBelow edge x).card
      = ((Finset.univ : Finset (Fin n)).bipartiteBelow edge y).card := by
    intro x y
    obtain ⟨σ, hσ, hauto⟩ := hvt x y
    refine Finset.card_bij (fun u _ => σ u) ?_ ?_ ?_
    · intro u hu
      simp only [Finset.mem_bipartiteBelow, Finset.mem_univ, true_and] at hu ⊢
      have h := (hauto u x).2 hu
      rwa [hσ] at h
    · intro a _ b _ h
      exact σ.injective h
    · intro w hw
      simp only [Finset.mem_bipartiteBelow, Finset.mem_univ, true_and] at hw ⊢
      refine ⟨σ.symm w, ?_, by simp⟩
      exact (hauto (σ.symm w) x).1 (by rw [Equiv.apply_symm_apply, hσ]; exact hw)
  have hIcard : ∀ u, ((Finset.univ : Finset (Fin n)).bipartiteBelow edge u).card = 2 := by
    intro u
    have hsum := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin n))) edge
    rw [Finset.sum_congr rfl (fun v _ => hNcard v),
      Finset.sum_congr rfl (fun w _ => hIconst w u)] at hsum
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    exact (Nat.eq_of_mul_eq_mul_left hn hsum).symm
  have hall : ∀ S : Finset (Fin n), S.card ≤
      (S.biUnion (fun v => (Finset.univ : Finset (Fin n)).bipartiteAbove edge v)).card := by
    intro S
    generalize hT : S.biUnion (fun v => (Finset.univ : Finset (Fin n)).bipartiteAbove edge v) = T
    have h1 : ∑ v ∈ S, (T.bipartiteAbove edge v).card = ∑ u ∈ T, (S.bipartiteBelow edge u).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow edge
    have h2 : ∀ v ∈ S, (T.bipartiteAbove edge v).card = 2 := by
      intro v hv
      rw [← hNcard v]
      congr 1
      ext u
      simp only [Finset.mem_bipartiteAbove, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hu
      rw [← hT]
      exact Finset.mem_biUnion.mpr ⟨v, hv, by simp [Finset.mem_bipartiteAbove, hu]⟩
    have h3 : ∀ u ∈ T, (S.bipartiteBelow edge u).card ≤ 2 := by
      intro u _
      rw [← hIcard u]
      apply Finset.card_le_card
      intro w hw
      simp only [Finset.mem_bipartiteBelow, Finset.mem_univ, true_and] at hw ⊢
      exact hw.2
    have h4 : S.card * 2 ≤ T.card * 2 := by
      calc S.card * 2 = ∑ v ∈ S, (T.bipartiteAbove edge v).card := by
            rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul]
        _ = ∑ u ∈ T, (S.bipartiteBelow edge u).card := h1
        _ ≤ ∑ u ∈ T, 2 := Finset.sum_le_sum h3
        _ = T.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
    omega
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective _).mp hall
  have hfedge : ∀ v, edge v (f v) := fun v => by
    have h := hfmem v
    simpa [Finset.mem_bipartiteAbove] using h
  have hex : ∀ v, ∃ w, edge v w ∧ w ≠ f v := by
    intro v
    obtain ⟨w, hw, hne⟩ := Finset.exists_mem_ne
      (s := (Finset.univ : Finset (Fin n)).bipartiteAbove edge v) (by rw [hNcard v]; norm_num) (f v)
    exact ⟨w, by simpa [Finset.mem_bipartiteAbove] using hw, hne⟩
  choose g hgedge hgne using hex
  have hfbij : Function.Bijective f := Finite.injective_iff_bijective.mp hfinj
  have hginj : Function.Injective g := by
    intro v v' hvv
    by_contra hne
    obtain ⟨w, hw⟩ := hfbij.2 (g v)
    have hwne : w ≠ v := by
      rintro rfl
      exact hgne w hw.symm
    have hwne' : w ≠ v' := by
      rintro rfl
      exact hgne w (hvv.symm.trans hw.symm)
    have hsub : ({w, v, v'} : Finset (Fin n)) ⊆
        (Finset.univ : Finset (Fin n)).bipartiteBelow edge (g v) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      simp only [Finset.mem_bipartiteBelow, Finset.mem_univ, true_and]
      rcases hz with h | h | h
      · rw [h, ← hw]
        exact hfedge w
      · rw [h]
        exact hgedge v
      · rw [h, hvv]
        exact hgedge v'
    have hc := Finset.card_le_card hsub
    rw [hIcard, Finset.card_insert_of_notMem (by simp [hwne, hwne']), Finset.card_pair hne] at hc
    omega
  have hgbij : Function.Bijective g := Finite.injective_iff_bijective.mp hginj
  refine ⟨![Equiv.ofBijective f hfbij, Equiv.ofBijective g hgbij], ?_, ?_⟩
  · intro v i
    fin_cases i
    · exact hfedge v
    · exact hgedge v
  · intro v u hvu
    have hpair : (Finset.univ : Finset (Fin n)).bipartiteAbove edge v = {f v, g v} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        simp only [Finset.mem_bipartiteAbove, Finset.mem_univ, true_and]
        rcases hz with h | h
        · rw [h]
          exact hfedge v
        · rw [h]
          exact hgedge v
      · rw [hNcard v, Finset.card_pair (hgne v).symm]
    have hu : u = f v ∨ u = g v := by
      have hmem : u ∈ (Finset.univ : Finset (Fin n)).bipartiteAbove edge v := by
        simp [Finset.mem_bipartiteAbove, hvu]
      rw [hpair] at hmem
      simpa using hmem
    rcases hu with h | h
    · refine ⟨0, h.symm, ?_⟩
      intro j hj
      fin_cases j
      · rfl
      · exact absurd (hj.trans h) (hgne v)
    · refine ⟨1, h.symm, ?_⟩
      intro j hj
      fin_cases j
      · exact absurd (hj.trans h).symm (hgne v)
      · rfl

end OMA.R_arxiv_2509_13432_R1_H2_R1

open OMA

open S_arxiv_2509_13432 R_arxiv_2509_13432_R1_H2_R1

theorem OMA.solution : OMA.R_arxiv_2509_13432_R1_H2_R1.H1 := by
  classical
  intro n hn E _hloop hconn hvt hdeg same
  obtain ⟨F, valid, cover⟩ := R_arxiv_2509_13432_R1_H2_R1.factor_for_aligned n hn E hvt hdeg
  refine ⟨F, valid, cover, ?_⟩
  let A := F 0
  let B := F 1
  let U := A⁻¹ * B
  let x : Fin n := ⟨0, hn⟩
  have he (v w : Fin n) : E v w ↔ A v = w ∨ B v = w := by
    constructor
    · intro hvw
      obtain ⟨i, hi, _⟩ := cover v w hvw
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · rintro (ha | hb)
      · rw [← ha]
        exact valid v 0
      · rw [← hb]
        exact valid v 1
  have hfree : U x ≠ x := by
    intro hx
    have hau : A (U x) = B x := A.apply_symm_apply (B x)
    have hba : F 1 x = F 0 x := hau.symm.trans (congrArg A hx)
    obtain ⟨i, _, hu⟩ := cover x (F 0 x) (valid x 0)
    exact (by decide : (0 : Fin 2) ≠ 1) ((hu 0 rfl).trans (hu 1 hba).symm)
  by_cases hall : ∀ v, U.SameCycle x v
  · left
    have orbit (v w : Fin n) : ∃ k : ℕ, (U ^ k) v = w :=
      ((hall v).symm.trans (hall w)).exists_nat_pow_eq
    have hcolors (v w : Fin n) : ∃ g : Equiv.Perm (Fin n), g v = w ∧
        ((Commute g A ∧ Commute g B) ∨ (g * A = B * g ∧ g * B = A * g)) := by
      obtain ⟨g, hg, hauto⟩ := hvt v w
      exact ⟨g, hg, global_color_of_single_orbit E F valid cover orbit g hauto⟩
    have hcentral (w : Fin n) : ∃ g : Equiv.Perm (Fin n),
        g x = w ∧ ∀ i : Fin 2, Commute g (F i) := by
      obtain ⟨g, hg, h0, h1⟩ := centralizer_transitive_of_swaps_of_cycle A B x (orbit x) hcolors w
      refine ⟨g, hg, ?_⟩
      intro i
      fin_cases i
      · exact h0
      · exact h1
    obtain ⟨k, hk⟩ := first_matching_pow_of_transitive_centralizer F x (orbit x) hcentral
    obtain ⟨m, hm, e, hU⟩ := singleOrbitChart U x hfree hall
    exact ⟨m, hm, e, hU, k, hk⟩
  · right
    exact orbitChart U A x
      (FaberAlternating.aligned_cycle A B E he same)
      (FaberAlternating.reach_classes A B E he same hconn x)
      hfree (Classical.not_forall.mp hall)


