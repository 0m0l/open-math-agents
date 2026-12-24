import OMAStatements.S_mo_75007

namespace OMA.P_mo_75007

open OMA.S_mo_75007

/-! ### Section 1: Basic Algebra & Seminorm Helpers -/

private lemma amHom_ext {A B : ArensMichaelAlg} {f g : AMHom A B}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr 1; funext x; exact h x

private lemma ralg_add_zero (A : RAlg) (x : A.Carrier) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private lemma ralg_add_neg_cancel (A : RAlg) (x : A.Carrier) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.neg_add_cancel]

private lemma ralg_zero_smul (A : RAlg) (x : A.Carrier) : A.smul 0 x = A.zero := by
  have h : A.add (A.smul 0 x) (A.smul 0 x) = A.smul 0 x := by
    rw [← A.add_smul, zero_add]
  have h2 := congrArg (fun y => A.add (A.neg (A.smul 0 x)) y) h
  rw [← A.add_assoc, A.neg_add_cancel, A.zero_add] at h2
  exact h2

private lemma ralg_neg_eq_neg_one_smul (A : RAlg) (x : A.Carrier) : A.neg x = A.smul (-1) x := by
  have h : A.add (A.smul (-1) x) x = A.zero := by
    calc A.add (A.smul (-1) x) x = A.add (A.smul (-1) x) (A.smul 1 x) := by rw [A.one_smul]
      _ = A.smul (-1 + 1) x := (A.add_smul (-1) 1 x).symm
      _ = A.zero := by rw [neg_add_cancel, ralg_zero_smul]
  have h2 := congrArg (fun y => A.add y (A.neg x)) h
  rw [A.add_assoc, ralg_add_neg_cancel, ralg_add_zero, A.zero_add] at h2
  exact h2.symm

private lemma ralg_sub_self (A : RAlg) (x : A.Carrier) : A.sub x x = A.zero :=
  ralg_add_neg_cancel A x

private lemma ralg_sub_zero (A : RAlg) (x : A.Carrier) : A.sub x A.zero = x := by
  dsimp only [RAlg.sub]
  have h0 : A.neg A.zero = A.zero := by
    have := A.neg_add_cancel A.zero
    rw [ralg_add_zero] at this; exact this
  rw [h0, ralg_add_zero]

private lemma ralg_sub_eq_add_sub (A : RAlg) (x y z : A.Carrier) :
    A.sub x z = A.add (A.sub x y) (A.sub y z) := by
  dsimp only [RAlg.sub]
  rw [A.add_assoc, ← A.add_assoc (A.neg y) y (A.neg z), A.neg_add_cancel, A.zero_add]

private lemma ralg_neg_sub (A : RAlg) (x y : A.Carrier) : A.neg (A.sub x y) = A.sub y x := by
  dsimp only [RAlg.sub]
  rw [ralg_neg_eq_neg_one_smul, A.smul_add, ← ralg_neg_eq_neg_one_smul,
      ralg_neg_eq_neg_one_smul A y, ← A.mul_smul, neg_mul_neg, one_mul, A.one_smul, A.add_comm]

private lemma amHom_map_zero {A B : ArensMichaelAlg} (f : AMHom A B) :
    f.toFun A.lmc.alg.zero = B.lmc.alg.zero := by
  have h := f.map_smul 0 A.lmc.alg.zero
  rw [ralg_zero_smul, ralg_zero_smul] at h
  exact h

private lemma amHom_map_sub {A B : ArensMichaelAlg} (f : AMHom A B) (x y : A.lmc.alg.Carrier) :
    f.toFun (A.lmc.alg.sub x y) = B.lmc.alg.sub (f.toFun x) (f.toFun y) := by
  dsimp only [RAlg.sub]
  rw [f.map_add, ralg_neg_eq_neg_one_smul, f.map_smul, ← ralg_neg_eq_neg_one_smul]

private lemma semi_neg {A : RAlg} (q : SubmultSeminorm A) (x : A.Carrier) :
    q.toFun (A.neg x) = q.toFun x := by
  rw [ralg_neg_eq_neg_one_smul, q.map_smul, abs_neg, abs_one, one_mul]

private lemma finSemiSum_nonneg (A : LMCAlg) (F : List A.Idx) (x : A.alg.Carrier) :
    0 ≤ finSemiSum A F x := by
  induction F with
  | nil => simp [finSemiSum]
  | cons i rest ih =>
    simp only [finSemiSum, List.map_cons, List.sum_cons]
    exact add_nonneg ((A.semi i).nonneg x) ih

private lemma netConverges_finSemiSum {A : LMCAlg} {D : DirectedPreorder}
    {x : D.Dom → A.alg.Carrier} {lim : A.alg.Carrier}
    (hx : NetConverges A D x lim) (F : List A.Idx) (ε : ℝ) (hε : 0 < ε) :
    ∃ d₀ : D.Dom, ∀ d : D.Dom, D.le d₀ d → finSemiSum A F (A.alg.sub (x d) lim) < ε := by
  induction F generalizing ε with
  | nil =>
    rcases D.nonempty with ⟨d₀⟩
    exact ⟨d₀, fun _ _ => by simpa [finSemiSum] using hε⟩
  | cons i rest ih =>
    have hε2 : 0 < ε / 2 := half_pos hε
    rcases hx i (ε / 2) hε2 with ⟨d₁, hd₁⟩
    rcases ih (ε / 2) hε2 with ⟨d₂, hd₂⟩
    rcases D.directed d₁ d₂ with ⟨d₀, h1, h2⟩
    refine ⟨d₀, fun d hd => ?_⟩
    simp only [finSemiSum, List.map_cons, List.sum_cons]
    have a1 := hd₁ d (D.trans h1 hd)
    have a2 := hd₂ d (D.trans h2 hd)
    simp only [finSemiSum] at a2
    linarith

/-! ### Section 2: Part 1 — Small Products in `ArensMichaelAlg` -/

private lemma hasSmallProduct {I : Type} (F : I → ArensMichaelAlg) : HasSmallProduct F := by
  let algP : RAlg :=
    { Carrier := ∀ i : I, (F i).lmc.alg.Carrier
      zero := fun i => (F i).lmc.alg.zero
      add := fun x y i => (F i).lmc.alg.add (x i) (y i)
      neg := fun x i => (F i).lmc.alg.neg (x i)
      smul := fun r x i => (F i).lmc.alg.smul r (x i)
      mul := fun x y i => (F i).lmc.alg.mul (x i) (y i)
      add_assoc := fun x y z => funext fun i => (F i).lmc.alg.add_assoc (x i) (y i) (z i)
      add_comm := fun x y => funext fun i => (F i).lmc.alg.add_comm (x i) (y i)
      zero_add := fun x => funext fun i => (F i).lmc.alg.zero_add (x i)
      neg_add_cancel := fun x => funext fun i => (F i).lmc.alg.neg_add_cancel (x i)
      smul_add := fun r x y => funext fun i => (F i).lmc.alg.smul_add r (x i) (y i)
      add_smul := fun r s x => funext fun i => (F i).lmc.alg.add_smul r s (x i)
      mul_smul := fun r s x => funext fun i => (F i).lmc.alg.mul_smul r s (x i)
      one_smul := fun x => funext fun i => (F i).lmc.alg.one_smul (x i)
      mul_assoc := fun x y z => funext fun i => (F i).lmc.alg.mul_assoc (x i) (y i) (z i)
      left_distrib := fun x y z => funext fun i => (F i).lmc.alg.left_distrib (x i) (y i) (z i)
      right_distrib := fun x y z => funext fun i => (F i).lmc.alg.right_distrib (x i) (y i) (z i)
      smul_mul := fun r x y => funext fun i => (F i).lmc.alg.smul_mul r (x i) (y i)
      mul_smul_right := fun r x y => funext fun i => (F i).lmc.alg.mul_smul_right r (x i) (y i) }
  let lmcP : LMCAlg :=
    { alg := algP
      Idx := Σ i : I, (F i).lmc.Idx
      semi := fun ⟨i, j⟩ =>
        { toFun := fun x => ((F i).lmc.semi j).toFun (x i)
          nonneg := fun x => ((F i).lmc.semi j).nonneg (x i)
          map_zero := ((F i).lmc.semi j).map_zero
          map_smul := fun r x => ((F i).lmc.semi j).map_smul r (x i)
          map_add := fun x y => ((F i).lmc.semi j).map_add (x i) (y i)
          map_mul := fun x y => ((F i).lmc.semi j).map_mul (x i) (y i) }
      hausdorff := fun x hx => funext fun i => (F i).lmc.hausdorff (x i) (fun j => hx ⟨i, j⟩) }
  let P : ArensMichaelAlg :=
    { lmc := lmcP
      complete := fun D x hx => by
        have hcomp : ∀ i : I, ∃ lim : (F i).lmc.alg.Carrier, NetConverges (F i).lmc D (fun d => x d i) lim :=
          fun i => (F i).complete D (fun d => x d i) (fun j ε hε => hx ⟨i, j⟩ ε hε)
        refine ⟨fun i => Classical.choose (hcomp i), fun ⟨i, j⟩ ε hε => ?_⟩
        exact Classical.choose_spec (hcomp i) j ε hε }
  let π : ∀ i : I, AMHom P (F i) := fun i =>
    { toFun := fun x => x i
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
      map_mul := fun _ _ => rfl
      continuous := fun j => ⟨[⟨i, j⟩], 1, zero_le_one, fun x => by simp [finSemiSum, P, lmcP]⟩ }
  refine ⟨P, π, fun Z g => ?_⟩
  let u : AMHom Z P :=
    { toFun := fun z i => (g i).toFun z
      map_add := fun x y => funext fun i => (g i).map_add x y
      map_smul := fun r x => funext fun i => (g i).map_smul r x
      map_mul := fun x y => funext fun i => (g i).map_mul x y
      continuous := fun p => (g p.1).continuous p.2 }
  refine ⟨u, fun i => amHom_ext fun _ => rfl, fun v hv => amHom_ext fun z => funext fun i => ?_⟩
  exact congrArg (fun τ : AMHom Z (F i) => τ.toFun z) (hv i)

/-! ### Section 3: Part 2 — Equalizers in `ArensMichaelAlg` -/

private lemma hasEqualizer {A B : ArensMichaelAlg} (f g : AMHom A B) : HasEqualizer f g := by
  let algE : RAlg :=
    { Carrier := { x : A.lmc.alg.Carrier // f.toFun x = g.toFun x }
      zero := ⟨A.lmc.alg.zero, (amHom_map_zero f).trans (amHom_map_zero g).symm⟩
      add := fun x y => ⟨A.lmc.alg.add x.1 y.1, by rw [f.map_add, g.map_add, x.2, y.2]⟩
      neg := fun x => ⟨A.lmc.alg.neg x.1, by
        rw [ralg_neg_eq_neg_one_smul, f.map_smul, g.map_smul, x.2]⟩
      smul := fun r x => ⟨A.lmc.alg.smul r x.1, by rw [f.map_smul, g.map_smul, x.2]⟩
      mul := fun x y => ⟨A.lmc.alg.mul x.1 y.1, by rw [f.map_mul, g.map_mul, x.2, y.2]⟩
      add_assoc := fun x y z => Subtype.ext (A.lmc.alg.add_assoc x.1 y.1 z.1)
      add_comm := fun x y => Subtype.ext (A.lmc.alg.add_comm x.1 y.1)
      zero_add := fun x => Subtype.ext (A.lmc.alg.zero_add x.1)
      neg_add_cancel := fun x => Subtype.ext (A.lmc.alg.neg_add_cancel x.1)
      smul_add := fun r x y => Subtype.ext (A.lmc.alg.smul_add r x.1 y.1)
      add_smul := fun r s x => Subtype.ext (A.lmc.alg.add_smul r s x.1)
      mul_smul := fun r s x => Subtype.ext (A.lmc.alg.mul_smul r s x.1)
      one_smul := fun x => Subtype.ext (A.lmc.alg.one_smul x.1)
      mul_assoc := fun x y z => Subtype.ext (A.lmc.alg.mul_assoc x.1 y.1 z.1)
      left_distrib := fun x y z => Subtype.ext (A.lmc.alg.left_distrib x.1 y.1 z.1)
      right_distrib := fun x y z => Subtype.ext (A.lmc.alg.right_distrib x.1 y.1 z.1)
      smul_mul := fun r x y => Subtype.ext (A.lmc.alg.smul_mul r x.1 y.1)
      mul_smul_right := fun r x y => Subtype.ext (A.lmc.alg.mul_smul_right r x.1 y.1) }
  let lmcE : LMCAlg :=
    { alg := algE
      Idx := A.lmc.Idx
      semi := fun i =>
        { toFun := fun x => (A.lmc.semi i).toFun x.1
          nonneg := fun x => (A.lmc.semi i).nonneg x.1
          map_zero := (A.lmc.semi i).map_zero
          map_smul := fun r x => (A.lmc.semi i).map_smul r x.1
          map_add := fun x y => (A.lmc.semi i).map_add x.1 y.1
          map_mul := fun x y => (A.lmc.semi i).map_mul x.1 y.1 }
      hausdorff := fun x hx => Subtype.ext (A.lmc.hausdorff x.1 hx) }
  let E : ArensMichaelAlg :=
    { lmc := lmcE
      complete := fun D x hx => by
        rcases A.complete D (fun d => (x d).1) hx with ⟨lim, hlim⟩
        have hfg : f.toFun lim = g.toFun lim := by
          have hsub0 : B.lmc.alg.sub (f.toFun lim) (g.toFun lim) = B.lmc.alg.zero := by
            apply B.lmc.hausdorff
            intro j
            have hnn := (B.lmc.semi j).nonneg (B.lmc.alg.sub (f.toFun lim) (g.toFun lim))
            apply le_antisymm _ hnn
            apply le_of_forall_pos_le_add
            intro ε hε
            rw [zero_add]
            rcases f.continuous j with ⟨Ff, Cf, hCf, hfc⟩
            rcases g.continuous j with ⟨Fg, Cg, hCg, hgc⟩
            have hCf1 : 0 < Cf + 1 := by linarith
            have hCg1 : 0 < Cg + 1 := by linarith
            rcases netConverges_finSemiSum hlim Ff (ε / (2 * (Cf + 1))) (div_pos hε (by linarith)) with ⟨d₁, hd₁⟩
            rcases netConverges_finSemiSum hlim Fg (ε / (2 * (Cg + 1))) (div_pos hε (by linarith)) with ⟨d₂, hd₂⟩
            rcases D.directed d₁ d₂ with ⟨d, h1, h2⟩
            have heq_d : f.toFun (x d).1 = g.toFun (x d).1 := (x d).2
            have htri : B.lmc.alg.sub (f.toFun lim) (g.toFun lim) =
                B.lmc.alg.add (B.lmc.alg.neg (B.lmc.alg.sub (f.toFun (x d).1) (f.toFun lim)))
                  (B.lmc.alg.sub (g.toFun (x d).1) (g.toFun lim)) := by
              rw [ralg_neg_sub, heq_d, ← ralg_sub_eq_add_sub]
            rw [htri, ← amHom_map_sub f, ← amHom_map_sub g]
            have hstep1 := (B.lmc.semi j).map_add
              (B.lmc.alg.neg (f.toFun (A.lmc.alg.sub (x d).1 lim)))
              (g.toFun (A.lmc.alg.sub (x d).1 lim))
            rw [semi_neg] at hstep1
            have h1' : (B.lmc.semi j).toFun (f.toFun (A.lmc.alg.sub (x d).1 lim)) ≤ ε / 2 := by
              calc (B.lmc.semi j).toFun (f.toFun (A.lmc.alg.sub (x d).1 lim))
                  ≤ Cf * finSemiSum A.lmc Ff (A.lmc.alg.sub (x d).1 lim) := hfc _
                _ ≤ (Cf + 1) * finSemiSum A.lmc Ff (A.lmc.alg.sub (x d).1 lim) :=
                    mul_le_mul_of_nonneg_right (by linarith) (finSemiSum_nonneg _ _ _)
                _ ≤ (Cf + 1) * (ε / (2 * (Cf + 1))) :=
                    mul_le_mul_of_nonneg_left (le_of_lt (hd₁ d h1)) (le_of_lt hCf1)
                _ = ε / 2 := by field_simp
            have h2' : (B.lmc.semi j).toFun (g.toFun (A.lmc.alg.sub (x d).1 lim)) ≤ ε / 2 := by
              calc (B.lmc.semi j).toFun (g.toFun (A.lmc.alg.sub (x d).1 lim))
                  ≤ Cg * finSemiSum A.lmc Fg (A.lmc.alg.sub (x d).1 lim) := hgc _
                _ ≤ (Cg + 1) * finSemiSum A.lmc Fg (A.lmc.alg.sub (x d).1 lim) :=
                    mul_le_mul_of_nonneg_right (by linarith) (finSemiSum_nonneg _ _ _)
                _ ≤ (Cg + 1) * (ε / (2 * (Cg + 1))) :=
                    mul_le_mul_of_nonneg_left (le_of_lt (hd₂ d h2)) (le_of_lt hCg1)
                _ = ε / 2 := by field_simp
            linarith
          have hadd := congrArg (fun y => B.lmc.alg.add y (g.toFun lim)) hsub0
          dsimp only [RAlg.sub] at hadd
          rw [B.lmc.alg.add_assoc, B.lmc.alg.neg_add_cancel, ralg_add_zero, B.lmc.alg.zero_add] at hadd
          exact hadd
        exact ⟨⟨lim, hfg⟩, hlim⟩ }
  let e : AMHom E A :=
    { toFun := Subtype.val
      map_add := fun _ _ => rfl
      map_smul := fun _ _ => rfl
      map_mul := fun _ _ => rfl
      continuous := fun j => ⟨[j], 1, zero_le_one, fun x => by simp [finSemiSum, E, lmcE]⟩ }
  refine ⟨E, e, amHom_ext fun x => x.2, fun Z u hu => ?_⟩
  let v : AMHom Z E :=
    { toFun := fun z => ⟨u.toFun z, congrArg (fun τ : AMHom Z B => τ.toFun z) hu⟩
      map_add := fun x y => Subtype.ext (u.map_add x y)
      map_smul := fun r x => Subtype.ext (u.map_smul r x)
      map_mul := fun x y => Subtype.ext (u.map_mul x y)
      continuous := fun j => u.continuous j }
  refine ⟨v, amHom_ext fun _ => rfl, fun w hw => amHom_ext fun z => Subtype.ext ?_⟩
  exact congrArg (fun τ : AMHom Z A => τ.toFun z) hw

/-! ### Section 4: Completeness of `ℝ` for Cauchy Nets -/

/-- Every Cauchy net in `ℝ` (with `|·|`) converges! -/
private lemma real_cauchy_net_converges (D : DirectedPreorder) (x : D.Dom → ℝ)
    (hx : ∀ ε : ℝ, 0 < ε → ∃ d₀, ∀ d₁ d₂, D.le d₀ d₁ → D.le d₀ d₂ → |x d₁ - x d₂| < ε) :
    ∃ lim : ℝ, ∀ ε : ℝ, 0 < ε → ∃ d₀, ∀ d, D.le d₀ d → |x d - lim| < ε := by
  let S : Set ℝ := { r : ℝ | ∃ d₀, ∀ d, D.le d₀ d → r ≤ x d }
  rcases hx 1 zero_lt_one with ⟨d1, hd1⟩
  have hS_ne : S.Nonempty := ⟨x d1 - 1, d1, fun d hd => by
    have h := abs_sub_lt_iff.mp (hd1 d d1 hd (D.refl d1))
    linarith⟩
  have hS_bdd : BddAbove S := ⟨x d1 + 1, fun r ⟨dr, hdr⟩ => by
    rcases D.directed d1 dr with ⟨d, h1, h2⟩
    have ha := hdr d h2
    have hb := abs_sub_lt_iff.mp (hd1 d d1 h1 (D.refl d1))
    linarith⟩
  let lim := sSup S
  refine ⟨lim, fun ε hε => ?_⟩
  rcases hx (ε / 2) (half_pos hε) with ⟨d₀, hd₀⟩
  refine ⟨d₀, fun d hd => ?_⟩
  have hle : x d - ε / 2 ≤ lim := by
    apply le_csSup hS_bdd
    refine ⟨d₀, fun d' hd' => ?_⟩
    have h := abs_sub_lt_iff.mp (hd₀ d' d hd' hd)
    linarith
  have hge : lim ≤ x d + ε / 2 := by
    apply csSup_le hS_ne
    rintro r ⟨dr, hdr⟩
    rcases D.directed d₀ dr with ⟨d', h1, h2⟩
    have ha := hdr d' h2
    have hb := abs_sub_lt_iff.mp (hd₀ d' d h1 hd)
    linarith
  rw [abs_sub_lt_iff]
  constructor <;> linarith

/-! ### Section 5: Banach Algebras `ℝ₀` (zero-mul `ℝ`), `0` (trivial), and `c₀(ℕ)` (zero-mul) -/

/-- `ℝ` with zero multiplication and `|·|` norm. -/
private def realZeroBanach : BanachAlg where
  alg :=
    { Carrier := ℝ
      zero := 0
      add := (· + ·)
      neg := (- ·)
      smul := (· * ·)
      mul := fun _ _ => 0
      add_assoc := add_assoc
      add_comm := add_comm
      zero_add := zero_add
      neg_add_cancel := neg_add_cancel
      smul_add := mul_add
      add_smul := add_mul
      mul_smul := mul_assoc
      one_smul := one_mul
      mul_assoc := fun _ _ _ => rfl
      left_distrib := fun _ _ _ => (add_zero 0).symm
      right_distrib := fun _ _ _ => (add_zero 0).symm
      smul_mul := fun _ _ _ => (mul_zero _).symm
      mul_smul_right := fun _ _ _ => (mul_zero _).symm }
  norm :=
    { toFun := fun x => |x|
      nonneg := abs_nonneg
      map_zero := abs_zero
      map_smul := abs_mul
      map_add := abs_add_le
      map_mul := fun x y => by simp [mul_nonneg (abs_nonneg x) (abs_nonneg y)] }
  hausdorff := fun x hx => abs_eq_zero.mp hx
  complete := fun D x hx => by
    rcases real_cauchy_net_converges D x (fun ε hε => by
      rcases hx () ε hε with ⟨d₀, hd₀⟩
      exact ⟨d₀, fun d₁ d₂ h1 h2 => by simpa [RAlg.sub, sub_eq_add_neg] using hd₀ d₁ d₂ h1 h2⟩) with ⟨lim, hlim⟩
    exact ⟨lim, fun _ ε hε => by
      rcases hlim ε hε with ⟨d₀, hd₀⟩
      exact ⟨d₀, fun d hd => by simpa [RAlg.sub, sub_eq_add_neg] using hd₀ d hd⟩⟩

/-- The trivial (one-point) Arens-Michael algebra. -/
private def trivialAM : ArensMichaelAlg where
  lmc :=
    { alg :=
        { Carrier := Unit
          zero := ()
          add := fun _ _ => ()
          neg := fun _ => ()
          smul := fun _ _ => ()
          mul := fun _ _ => ()
          add_assoc := fun _ _ _ => rfl
          add_comm := fun _ _ => rfl
          zero_add := fun _ => rfl
          neg_add_cancel := fun _ => rfl
          smul_add := fun _ _ _ => rfl
          add_smul := fun _ _ _ => rfl
          mul_smul := fun _ _ _ => rfl
          one_smul := fun _ => rfl
          mul_assoc := fun _ _ _ => rfl
          left_distrib := fun _ _ _ => rfl
          right_distrib := fun _ _ _ => rfl
          smul_mul := fun _ _ _ => rfl
          mul_smul_right := fun _ _ _ => rfl }
      Idx := Unit
      semi := fun _ =>
        { toFun := fun _ => 0
          nonneg := fun _ => le_refl 0
          map_zero := rfl
          map_smul := fun _ _ => (mul_zero _).symm
          map_add := fun _ _ => by norm_num
          map_mul := fun _ _ => by norm_num }
      hausdorff := fun _ _ => rfl }
  complete := fun D _ _ => ⟨(), fun _ _ hε => by rcases D.nonempty with ⟨d₀⟩; exact ⟨d₀, fun _ _ => hε⟩⟩

/-- Sequences `f : ℕ → ℝ` vanishing at infinity (`c₀(ℕ)`). -/
private def IsC0 (f : Nat → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : Nat, ∀ k : Nat, N ≤ k → |f k| < ε

private lemma isC0_bddAbove {f : Nat → ℝ} (hf : IsC0 f) :
    BddAbove (Set.range (fun k : Nat => |f k|)) := by
  rcases hf 1 zero_lt_one with ⟨N, hN⟩
  have hfin : ∀ M : Nat, ∃ B : ℝ, 0 ≤ B ∧ ∀ k : Nat, k < M → |f k| ≤ B := by
    intro M
    induction M with
    | zero => exact ⟨0, le_refl 0, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ m ih =>
      rcases ih with ⟨B, hB, hm⟩
      refine ⟨max B |f m|, le_trans hB (le_max_left _ _), fun k hk => ?_⟩
      by_cases h : k < m
      · exact le_trans (hm k h) (le_max_left _ _)
      · have heq : k = m := by omega
        subst heq; exact le_max_right _ _
  rcases hfin N with ⟨B, _, hB⟩
  refine ⟨max B 1, ?_⟩
  rintro r ⟨k, rfl⟩
  by_cases h : k < N
  · exact le_trans (hB k h) (le_max_left _ _)
  · exact le_trans (le_of_lt (hN k (by omega))) (le_max_right _ _)

private noncomputable def c0Norm (f : Nat → ℝ) : ℝ :=
  sSup (Set.range (fun k : Nat => |f k|))

private lemma c0Norm_nonneg {f : Nat → ℝ} (hf : IsC0 f) : 0 ≤ c0Norm f :=
  le_trans (abs_nonneg (f 0)) (le_csSup (isC0_bddAbove hf) ⟨0, rfl⟩)

private lemma abs_le_c0Norm {f : Nat → ℝ} (hf : IsC0 f) (k : Nat) : |f k| ≤ c0Norm f :=
  le_csSup (isC0_bddAbove hf) ⟨k, rfl⟩

private lemma c0Norm_le {f : Nat → ℝ} {M : ℝ} (hM : ∀ k : Nat, |f k| ≤ M) : c0Norm f ≤ M :=
  csSup_le ⟨|f 0|, 0, rfl⟩ (by rintro r ⟨k, rfl⟩; exact hM k)

private lemma smul_c0 (r : ℝ) {f : Nat → ℝ} (hf : IsC0 f) : IsC0 (fun k => r * f k) := by
  intro ε hε
  rcases hf (ε / (|r| + 1)) (div_pos hε (by linarith [abs_nonneg r])) with ⟨N, hN⟩
  refine ⟨N, fun k hk => ?_⟩
  rw [abs_mul]
  have h1 : |r| * |f k| ≤ (|r| + 1) * |f k| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  have h2 : (|r| + 1) * |f k| < (|r| + 1) * (ε / (|r| + 1)) :=
    mul_lt_mul_of_pos_left (hN k hk) (by linarith [abs_nonneg r])
  have h3 : (|r| + 1) * (ε / (|r| + 1)) = ε := by
    have hne : |r| + 1 ≠ 0 := by linarith [abs_nonneg r]
    field_simp
  linarith

private def c0Alg : RAlg where
  Carrier := { f : Nat → ℝ // IsC0 f }
  zero := ⟨fun _ => 0, fun _ hε => ⟨0, fun _ _ => by simpa using hε⟩⟩
  add := fun f g => ⟨fun k => f.1 k + g.1 k, fun ε hε => by
    rcases f.2 (ε / 2) (half_pos hε) with ⟨N₁, h1⟩
    rcases g.2 (ε / 2) (half_pos hε) with ⟨N₂, h2⟩
    refine ⟨max N₁ N₂, fun k hk => ?_⟩
    have a1 := h1 k (le_trans (le_max_left _ _) hk)
    have a2 := h2 k (le_trans (le_max_right _ _) hk)
    linarith [abs_add_le (f.1 k) (g.1 k)]⟩
  neg := fun f => ⟨fun k => -(f.1 k), fun ε hε => by
    rcases f.2 ε hε with ⟨N, hN⟩
    exact ⟨N, fun k hk => by simpa [abs_neg] using hN k hk⟩⟩
  smul := fun r f => ⟨fun k => r * f.1 k, smul_c0 r f.2⟩
  mul := fun _ _ => ⟨fun _ => 0, fun _ hε => ⟨0, fun _ _ => by simpa using hε⟩⟩
  add_assoc := fun _ _ _ => Subtype.ext (funext fun _ => add_assoc _ _ _)
  add_comm := fun _ _ => Subtype.ext (funext fun _ => add_comm _ _)
  zero_add := fun _ => Subtype.ext (funext fun _ => zero_add _)
  neg_add_cancel := fun _ => Subtype.ext (funext fun _ => neg_add_cancel _)
  smul_add := fun _ _ _ => Subtype.ext (funext fun _ => mul_add _ _ _)
  add_smul := fun _ _ _ => Subtype.ext (funext fun _ => add_mul _ _ _)
  mul_smul := fun _ _ _ => Subtype.ext (funext fun _ => mul_assoc _ _ _)
  one_smul := fun _ => Subtype.ext (funext fun _ => one_mul _)
  mul_assoc := fun _ _ _ => rfl
  left_distrib := fun _ _ _ => Subtype.ext (funext fun _ => (add_zero 0).symm)
  right_distrib := fun _ _ _ => Subtype.ext (funext fun _ => (add_zero 0).symm)
  smul_mul := fun _ _ _ => Subtype.ext (funext fun _ => (mul_zero _).symm)
  mul_smul_right := fun _ _ _ => Subtype.ext (funext fun _ => (mul_zero _).symm)

private noncomputable def c0NormSemi : SubmultSeminorm c0Alg where
  toFun := fun f => c0Norm f.1
  nonneg := fun f => c0Norm_nonneg f.2
  map_zero := le_antisymm (c0Norm_le fun _ => by simp [c0Alg]) (c0Norm_nonneg c0Alg.zero.2)
  map_smul := fun r f => by
    apply le_antisymm
    · apply c0Norm_le; intro k
      dsimp only [c0Alg]
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le_c0Norm f.2 k) (abs_nonneg r)
    · by_cases hr : r = 0
      · subst hr; rw [abs_zero, zero_mul]; exact c0Norm_nonneg (smul_c0 0 f.2)
      · have hrp : 0 < |r| := abs_pos.mpr hr
        rw [← le_div_iff₀' hrp]
        apply c0Norm_le; intro k
        rw [le_div_iff₀' hrp, ← abs_mul]
        exact abs_le_c0Norm (smul_c0 r f.2) k
  map_add := fun f g => c0Norm_le fun k =>
    le_trans (abs_add_le (f.1 k) (g.1 k)) (add_le_add (abs_le_c0Norm f.2 k) (abs_le_c0Norm g.2 k))
  map_mul := fun f g => by
    have h0 : c0Norm (fun _ => (0 : ℝ)) = 0 :=
      le_antisymm (c0Norm_le fun _ => by simp) (c0Norm_nonneg (fun _ hε => ⟨0, fun _ _ => by simpa using hε⟩))
    exact le_trans (le_of_eq h0) (mul_nonneg (c0Norm_nonneg f.2) (c0Norm_nonneg g.2))

private lemma c0_hausdorff (f : c0Alg.Carrier) (hf : c0NormSemi.toFun f = 0) : f = c0Alg.zero :=
  Subtype.ext (funext fun k => by
    dsimp only [c0NormSemi] at hf
    dsimp only [c0Alg]
    have h1 := abs_le_c0Norm f.2 k
    rw [hf] at h1
    exact abs_eq_zero.mp (le_antisymm h1 (abs_nonneg _)))

private lemma c0_complete :
    IsComplete
      { alg := c0Alg
        Idx := Unit
        semi := fun _ => c0NormSemi
        hausdorff := fun x hx => c0_hausdorff x (hx ()) } := by
  intro D x hx
  have hpt : ∀ k : Nat, ∃ lim : ℝ, ∀ ε : ℝ, 0 < ε → ∃ d₀, ∀ d, D.le d₀ d → |(x d).1 k - lim| < ε := by
    intro k
    apply real_cauchy_net_converges D (fun d => (x d).1 k)
    intro ε hε
    rcases hx () ε hε with ⟨d₀, hd₀⟩
    refine ⟨d₀, fun d₁ d₂ h1 h2 => ?_⟩
    have hle := abs_le_c0Norm (c0Alg.sub (x d₁) (x d₂)).2 k
    dsimp only [RAlg.sub, c0Alg] at hle
    rw [← sub_eq_add_neg] at hle
    exact lt_of_le_of_lt hle (hd₀ d₁ d₂ h1 h2)
  let limFn (k : Nat) : ℝ := Classical.choose (hpt k)
  have hlim_pt : ∀ k ε, 0 < ε → ∃ d₀, ∀ d, D.le d₀ d → |(x d).1 k - limFn k| < ε :=
    fun k => Classical.choose_spec (hpt k)
  have hunif : ∀ ε : ℝ, 0 < ε → ∃ d₀, ∀ d, D.le d₀ d → ∀ k : Nat, |(x d).1 k - limFn k| ≤ ε / 2 := by
    intro ε hε
    rcases hx () (ε / 2) (half_pos hε) with ⟨d₀, hd₀⟩
    refine ⟨d₀, fun d hd k => ?_⟩
    apply le_of_forall_pos_le_add
    intro δ hδ
    rcases hlim_pt k δ hδ with ⟨d₁, hd₁⟩
    rcases D.directed d₀ d₁ with ⟨d₂, h20, h21⟩
    have h12 : |(x d).1 k - (x d₂).1 k| < ε / 2 := by
      have hle := abs_le_c0Norm (c0Alg.sub (x d) (x d₂)).2 k
      dsimp only [RAlg.sub, c0Alg] at hle
      rw [← sub_eq_add_neg] at hle
      exact lt_of_le_of_lt hle (hd₀ d d₂ hd h20)
    have h2l := hd₁ d₂ h21
    have htri : (x d).1 k - limFn k = ((x d).1 k - (x d₂).1 k) + ((x d₂).1 k - limFn k) :=
      (sub_add_sub_cancel _ _ _).symm
    rw [htri]
    linarith [abs_add_le ((x d).1 k - (x d₂).1 k) ((x d₂).1 k - limFn k)]
  have hlim_c0 : IsC0 limFn := by
    intro ε hε
    rcases hunif ε hε with ⟨d₀, hd₀⟩
    rcases (x d₀).2 (ε / 2) (half_pos hε) with ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    have h1 := hd₀ d₀ (D.refl d₀) k
    have h2 := hN k hk
    have htri : limFn k = (x d₀).1 k - ((x d₀).1 k - limFn k) := (sub_sub_cancel _ _).symm
    rw [htri]
    have h3 := abs_sub_le ((x d₀).1 k) 0 ((x d₀).1 k - limFn k)
    rw [sub_zero, zero_sub, abs_neg] at h3
    linarith
  refine ⟨⟨limFn, hlim_c0⟩, fun _ ε hε => ?_⟩
  rcases hunif ε hε with ⟨d₀, hd₀⟩
  refine ⟨d₀, fun d hd => ?_⟩
  have hle : c0Norm (fun k => (x d).1 k + -limFn k) ≤ ε / 2 :=
    c0Norm_le fun k => by rw [← sub_eq_add_neg]; exact hd₀ d hd k
  dsimp only [c0NormSemi, RAlg.sub, c0Alg]
  linarith

private noncomputable def c0Banach : BanachAlg where
  alg := c0Alg
  norm := c0NormSemi
  hausdorff := c0_hausdorff
  complete := c0_complete

/-! ### Section 6: Counterexample Diagrams `D₁`, `D₂` and Proof of Part 3 -/

private lemma inv_c0 (n : Nat) : IsC0 (fun k : Nat => (1 : ℝ) / ((k + n + 1 : Nat) : ℝ)) := by
  intro ε hε
  rcases exists_nat_gt (1 / ε) with ⟨N, hN⟩
  refine ⟨N, fun k hk => ?_⟩
  have hpos : (0 : ℝ) < ((k + n + 1 : Nat) : ℝ) := by positivity
  rw [abs_of_pos (div_pos one_pos hpos), div_lt_iff₀ hpos]
  have hNk : (N : ℝ) ≤ ((k + n + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : N ≤ k + n + 1)
  have h1 : 1 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
  nlinarith

private lemma shift_c0 {f : Nat → ℝ} (hf : IsC0 f) : IsC0 (fun k => f (k + 1)) := by
  intro ε hε
  rcases hf ε hε with ⟨N, hN⟩
  exact ⟨N, fun k hk => hN (k + 1) (by omega)⟩

private noncomputable def shiftHom : AMHom c0Banach.toArensMichael c0Banach.toArensMichael where
  toFun := fun f => ⟨fun k => f.1 (k + 1), shift_c0 f.2⟩
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl
  map_mul := fun _ _ => rfl
  continuous := fun _ => ⟨[()], 1, zero_le_one, fun f => by
    simp only [finSemiSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul,
      BanachAlg.toArensMichael, c0Banach]
    exact c0Norm_le fun k => abs_le_c0Norm f.2 (k + 1)⟩

private noncomputable def D1 : SeqDiagram where
  obj := fun _ => realZeroBanach.toArensMichael
  step := fun _ => AMHom.id realZeroBanach.toArensMichael

private noncomputable def D2 : SeqDiagram where
  obj := fun _ => c0Banach.toArensMichael
  step := fun _ => shiftHom

private noncomputable def alphaHom (n : Nat) : AMHom (D1.obj n) (D2.obj n) where
  toFun := fun (r : ℝ) => ⟨fun k => r / ((k + n + 1 : Nat) : ℝ), fun ε hε => by
    rcases (inv_c0 n) (ε / (|r| + 1)) (div_pos hε (by linarith [abs_nonneg r])) with ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    have hpos : (0 : ℝ) < ((k + n + 1 : Nat) : ℝ) := by positivity
    dsimp only
    rw [div_eq_mul_inv, abs_mul]
    have h1 := hN k hk
    dsimp only at h1
    rw [one_div] at h1
    have h2 : |r| * |((k + n + 1 : Nat) : ℝ)⁻¹| ≤ (|r| + 1) * |((k + n + 1 : Nat) : ℝ)⁻¹| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have h3 : (|r| + 1) * |((k + n + 1 : Nat) : ℝ)⁻¹| < (|r| + 1) * (ε / (|r| + 1)) :=
      mul_lt_mul_of_pos_left h1 (by linarith [abs_nonneg r])
    have h4 : (|r| + 1) * (ε / (|r| + 1)) = ε := by
      have hne : |r| + 1 ≠ 0 := by linarith [abs_nonneg r]
      field_simp
    linarith⟩
  map_add := fun (r s : ℝ) => Subtype.ext (funext fun k => add_div r s _)
  map_smul := fun (r s : ℝ) => Subtype.ext (funext fun k => mul_div_assoc r s _)
  map_mul := fun _ _ => Subtype.ext (funext fun k => zero_div _)
  continuous := fun _ => ⟨[()], 1, zero_le_one, fun (r : ℝ) => by
    simp only [finSemiSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul,
      D1, D2, BanachAlg.toArensMichael, realZeroBanach, c0Banach, c0NormSemi]
    apply c0Norm_le; intro k
    have hge1 : (1 : ℝ) ≤ ((k + n + 1 : Nat) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + n + 1)
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < ((k + n + 1 : Nat) : ℝ))]
    exact div_le_self (abs_nonneg r) hge1⟩

private noncomputable def alphaNT : SeqNatTrans D1 D2 where
  app := alphaHom
  naturality := fun n => amHom_ext fun (r : ℝ) => Subtype.ext (funext fun k => by
    dsimp only [AMHom.comp, D1, D2, shiftHom, alphaHom, AMHom.id]
    have h1 : k + 1 + n + 1 = k + (n + 1) + 1 := by omega
    rw [h1])

private noncomputable def gHom (n : Nat) : AMHom (D2.obj n) (D2.obj n) where
  toFun := fun f =>
    ⟨fun k => f.1 (k + 1) - (((k + n + 1 : Nat) : ℝ) / ((k + n + 2 : Nat) : ℝ)) * f.1 k,
     fun ε hε => by
       rcases f.2 (ε / 2) (half_pos hε) with ⟨N, hN⟩
       refine ⟨N, fun k hk => ?_⟩
       have h1 := hN (k + 1) (by omega)
       have h2 := hN k hk
       have hpos2 : (0 : ℝ) < ((k + n + 2 : Nat) : ℝ) := by positivity
       have hle1 : ((k + n + 1 : Nat) : ℝ) / ((k + n + 2 : Nat) : ℝ) ≤ 1 := by
         rw [div_le_one hpos2]; exact_mod_cast (by omega : k + n + 1 ≤ k + n + 2)
       have hnn : (0 : ℝ) ≤ ((k + n + 1 : Nat) : ℝ) / ((k + n + 2 : Nat) : ℝ) := by positivity
       have h3 : |(((k + n + 1 : Nat) : ℝ) / ((k + n + 2 : Nat) : ℝ)) * f.1 k| ≤ |f.1 k| := by
         rw [abs_mul, abs_of_nonneg hnn]
         exact mul_le_of_le_one_left (abs_nonneg _) hle1
       have htri := abs_sub_le (f.1 (k + 1)) 0 ((((k + n + 1 : Nat) : ℝ) / ((k + n + 2 : Nat) : ℝ)) * f.1 k)
       rw [sub_zero, zero_sub, abs_neg] at htri
       linarith⟩
  map_add := fun f g => Subtype.ext (funext fun k => by dsimp only [D2, BanachAlg.toArensMichael, c0Banach, c0Alg]; ring)
  map_smul := fun r f => Subtype.ext (funext fun k => by dsimp only [D2, BanachAlg.toArensMichael, c0Banach, c0Alg]; ring)
  map_mul := fun _ _ => Subtype.ext (funext fun k => by dsimp only [D2, BanachAlg.toArensMichael, c0Banach, c0Alg]; ring)
  continuous := fun _ => ⟨[()], 2, by norm_num, fun f => by
    simp only [finSemiSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      D2, BanachAlg.toArensMichael, c0Banach, c0NormSemi]
    apply c0Norm_le; intro k
    have hpos2 : (0 : ℝ) < ((k + n + 2 : Nat) : ℝ) := by positivity
    have hle1 : ((k + n + 1 : Nat) : ℝ) / ((k + n + 2 : Nat) : ℝ) ≤ 1 := by
      rw [div_le_one hpos2]; exact_mod_cast (by omega : k + n + 1 ≤ k + n + 2)
    have hnn : (0 : ℝ) ≤ ((k + n + 1 : Nat) : ℝ) / ((k + n + 2 : Nat) : ℝ) := by positivity
    have h1 := abs_le_c0Norm f.2 (k + 1)
    have h2 := abs_le_c0Norm f.2 k
    have h3 : |(((k + n + 1 : Nat) : ℝ) / ((k + n + 2 : Nat) : ℝ)) * f.1 k| ≤ c0Norm f.1 := by
      rw [abs_mul, abs_of_nonneg hnn]
      exact le_trans (mul_le_of_le_one_left (abs_nonneg _) hle1) h2
    have htri := abs_sub_le (f.1 (k + 1)) 0 ((((k + n + 1 : Nat) : ℝ) / ((k + n + 2 : Nat) : ℝ)) * f.1 k)
    rw [sub_zero, zero_sub, abs_neg] at htri
    linarith⟩

private noncomputable def gNT : SeqNatTrans D2 D2 where
  app := gHom
  naturality := fun n => amHom_ext fun f => Subtype.ext (funext fun k => by
    dsimp only [AMHom.comp, D2, shiftHom, gHom]
    have h1 : k + 1 + n + 1 = k + (n + 1) + 1 := by omega
    have h2 : k + 1 + n + 2 = k + (n + 1) + 2 := by omega
    rw [h1, h2])

private def zeroHom (A B : ArensMichaelAlg) : AMHom A B where
  toFun := fun _ => B.lmc.alg.zero
  map_add := fun _ _ => (B.lmc.alg.zero_add B.lmc.alg.zero).symm
  map_smul := fun r _ => by
    have h2 := B.lmc.alg.smul_add r B.lmc.alg.zero B.lmc.alg.zero
    rw [B.lmc.alg.zero_add] at h2
    have h3 := congrArg (fun y => B.lmc.alg.add (B.lmc.alg.neg (B.lmc.alg.smul r B.lmc.alg.zero)) y) h2
    rw [← B.lmc.alg.add_assoc, B.lmc.alg.neg_add_cancel, B.lmc.alg.zero_add] at h3
    exact h3
  map_mul := fun _ _ => by
    have h := B.lmc.alg.left_distrib B.lmc.alg.zero B.lmc.alg.zero B.lmc.alg.zero
    rw [B.lmc.alg.zero_add] at h
    have h2 := congrArg (fun y => B.lmc.alg.add (B.lmc.alg.neg (B.lmc.alg.mul B.lmc.alg.zero B.lmc.alg.zero)) y) h
    rw [← B.lmc.alg.add_assoc, B.lmc.alg.neg_add_cancel, B.lmc.alg.zero_add] at h2
    exact h2
  continuous := fun j => ⟨[], 0, le_refl 0, fun _ => by simp [(B.lmc.semi j).map_zero, finSemiSum]⟩

private noncomputable def hNT : SeqNatTrans D2 D2 where
  app := fun n => zeroHom (D2.obj n) (D2.obj n)
  naturality := fun _ => amHom_ext fun _ => Subtype.ext (funext fun _ => rfl)

private lemma alpha_isEqualizer (n : Nat) :
    IsEqualizer (gNT.app n) (hNT.app n) (alphaNT.app n) ∧ IsMono (alphaNT.app n) := by
  have heq : IsEqualizer (gNT.app n) (hNT.app n) (alphaNT.app n) := by
    refine ⟨amHom_ext fun (r : ℝ) => Subtype.ext (funext fun k => ?_), fun Z u hu => ?_⟩
    · dsimp only [AMHom.comp, gNT, hNT, alphaNT, gHom, zeroHom, alphaHom, D2, BanachAlg.toArensMichael, c0Banach, c0Alg]
      have hne1 : ((k + n + 1 : Nat) : ℝ) ≠ 0 := by positivity
      have hne2 : ((k + n + 2 : Nat) : ℝ) ≠ 0 := by positivity
      have h1 : k + 1 + n + 1 = k + n + 2 := by omega
      rw [h1]; field_simp; ring
    · -- Any u : Z → c₀(ℕ) with gHom n ∘ u = 0 satisfies u(z)(k) = ((n+1) * u(z)(0)) / (k + n + 1)!
      have hu_rec : ∀ (z : Z.lmc.alg.Carrier) (k : Nat),
          (u.toFun z).1 k = (((n + 1 : Nat) : ℝ) * (u.toFun z).1 0) / ((k + n + 1 : Nat) : ℝ) := by
        intro z k
        induction k with
        | zero =>
          have hne : ((0 + n + 1 : Nat) : ℝ) ≠ 0 := by positivity
          have h1 : 0 + n + 1 = n + 1 := by omega
          rw [h1]; field_simp
        | succ m ih =>
          have hg0 : ((gHom n).toFun (u.toFun z)).1 m = 0 :=
            congrFun (congrArg Subtype.val (congrArg (fun τ : AMHom Z (D2.obj n) => τ.toFun z) hu)) m
          dsimp only [gHom] at hg0
          have hstep : (u.toFun z).1 (m + 1) =
              (((m + n + 1 : Nat) : ℝ) / ((m + n + 2 : Nat) : ℝ)) * (u.toFun z).1 m := sub_eq_zero.mp hg0
          rw [hstep, ih]
          have hne1 : ((m + n + 1 : Nat) : ℝ) ≠ 0 := by positivity
          have hne2 : ((m + n + 2 : Nat) : ℝ) ≠ 0 := by positivity
          have h1 : m + 1 + n + 1 = m + n + 2 := by omega
          rw [h1]; field_simp
      let v : AMHom Z (D1.obj n) :=
        { toFun := fun z => ((n + 1 : Nat) : ℝ) * (u.toFun z).1 0
          map_add := fun x y => by
            have := congrFun (congrArg Subtype.val (u.map_add x y)) 0
            dsimp only [D2, BanachAlg.toArensMichael, c0Banach, c0Alg] at this
            dsimp only [D1, BanachAlg.toArensMichael, realZeroBanach]
            rw [this, mul_add]
          map_smul := fun r x => by
            have := congrFun (congrArg Subtype.val (u.map_smul r x)) 0
            dsimp only [D2, BanachAlg.toArensMichael, c0Banach, c0Alg] at this
            dsimp only [D1, BanachAlg.toArensMichael, realZeroBanach]
            rw [this]; ring
          map_mul := fun x y => by
            have := congrFun (congrArg Subtype.val (u.map_mul x y)) 0
            dsimp only [D2, BanachAlg.toArensMichael, c0Banach, c0Alg] at this
            dsimp only [D1, BanachAlg.toArensMichael, realZeroBanach]
            rw [this, mul_zero]
          continuous := fun _ => by
            rcases u.continuous () with ⟨F, C, hC, huc⟩
            refine ⟨F, ((n + 1 : Nat) : ℝ) * C, mul_nonneg (by positivity) hC, fun z => ?_⟩
            dsimp only [D1, BanachAlg.toArensMichael, realZeroBanach]
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : Nat) : ℝ)), mul_assoc]
            exact mul_le_mul_of_nonneg_left (le_trans (abs_le_c0Norm (u.toFun z).2 0) (huc z)) (by positivity) }
      refine ⟨v, amHom_ext fun z => Subtype.ext (funext fun k => by
        dsimp only [AMHom.comp, alphaNT, alphaHom, v]; exact (hu_rec z k).symm), fun w hw => amHom_ext fun z => ?_⟩
      have h0 := congrFun (congrArg Subtype.val (congrArg (fun τ : AMHom Z (D2.obj n) => τ.toFun z) hw)) 0
      dsimp only [AMHom.comp, alphaNT, alphaHom, v, D1, BanachAlg.toArensMichael, realZeroBanach] at h0 ⊢
      have hne : ((n + 1 : Nat) : ℝ) ≠ 0 := by positivity
      have h1 : 0 + n + 1 = n + 1 := by omega
      rw [h1] at h0
      rw [← h0, mul_div_cancel₀ _ hne]
  refine ⟨heq, fun Z u v huv => ?_⟩
  have hgu : AMHom.comp (gNT.app n) (AMHom.comp (alphaNT.app n) u) =
      AMHom.comp (hNT.app n) (AMHom.comp (alphaNT.app n) u) := by
    apply amHom_ext; intro z
    exact congrArg (fun τ : AMHom (D1.obj n) (D2.obj n) => τ.toFun (u.toFun z)) heq.1
  rcases heq.2 Z (AMHom.comp (alphaNT.app n) u) hgu with ⟨w, _, huniq⟩
  exact (huniq u rfl).trans (huniq v huv.symm).symm

private lemma D2_trans_apply (m n : Nat) (h : m ≤ n) (f : (D2.obj m).lmc.alg.Carrier) (k : Nat) :
    ((D2.trans h).toFun f).1 k = f.1 (k + (n - m)) := by
  induction n generalizing k with
  | zero =>
    have hm : m = 0 := Nat.eq_zero_of_le_zero h
    subst hm
    simp [SeqDiagram.trans, AMHom.id]
  | succ n ih =>
    by_cases heq : m = n + 1
    · subst heq
      simp [SeqDiagram.trans, AMHom.id]
    · have hmn : m ≤ n := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h heq)
      have htr : D2.trans h = AMHom.comp (D2.step n) (D2.trans hmn) := by
        conv_lhs => unfold SeqDiagram.trans
        rw [dif_neg heq]
      rw [htr]
      change ((D2.trans hmn).toFun f).1 (k + 1) = f.1 (k + (n + 1 - m))
      rw [ih hmn (k + 1)]
      have h1 : k + 1 + (n - m) = k + (n + 1 - m) := by omega
      rw [h1]

private lemma D2_cocone_zero {B : ArensMichaelAlg} (coc : SeqCocone D2 B) (n : Nat)
    (f : (D2.obj n).lmc.alg.Carrier) : (coc.inj n).toFun f = B.lmc.alg.zero := by
  have hcomm_trans : ∀ (m : Nat) (h : n ≤ m), AMHom.comp (coc.inj m) (D2.trans h) = coc.inj n := by
    intro m h
    induction m with
    | zero =>
      have hn : n = 0 := Nat.eq_zero_of_le_zero h
      subst hn; apply amHom_ext; intro _; simp [SeqDiagram.trans, AMHom.comp, AMHom.id]
    | succ m ih =>
      by_cases heq : n = m + 1
      · subst heq; apply amHom_ext; intro _; simp [SeqDiagram.trans, AMHom.comp, AMHom.id]
      · have hnm : n ≤ m := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h heq)
        have htr : D2.trans h = AMHom.comp (D2.step m) (D2.trans hnm) := by
          conv_lhs => unfold SeqDiagram.trans
          rw [dif_neg heq]
        rw [htr]
        have hassoc : AMHom.comp (coc.inj (m + 1)) (AMHom.comp (D2.step m) (D2.trans hnm)) =
            AMHom.comp (AMHom.comp (coc.inj (m + 1)) (D2.step m)) (D2.trans hnm) := amHom_ext fun _ => rfl
        rw [hassoc, coc.comm m, ih hnm]
  apply B.lmc.hausdorff
  intro j
  apply le_antisymm _ ((B.lmc.semi j).nonneg _)
  apply le_of_forall_pos_le_add
  intro ε hε
  rw [zero_add]
  rcases (coc.inj n).continuous j with ⟨F, C, hC, hcont⟩
  -- For any N, truncate f to f_N (supported on k < N); then D2.trans (n ≤ n + N) f_N = 0, so coc.inj n f_N = 0!
  have hF_len : ∀ (L : List (D2.obj n).lmc.Idx) (x : (D2.obj n).lmc.alg.Carrier),
      finSemiSum (D2.obj n).lmc L x = (L.length : ℝ) * c0Norm x.1 := by
    intro L x
    induction L with
    | nil => simp [finSemiSum]
    | cons _ rest ih =>
      simp only [finSemiSum, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at ih ⊢
      dsimp only [D2, BanachAlg.toArensMichael, c0Banach, c0NormSemi] at ih ⊢
      linarith
  have hKpos : 0 < C * (F.length : ℝ) + 1 := by positivity
  rcases f.2 (ε / (C * (F.length : ℝ) + 1)) (div_pos hε hKpos) with ⟨N, hN⟩
  let fN : (D2.obj n).lmc.alg.Carrier :=
    ⟨fun k => if k < N then f.1 k else 0, fun δ hδ => ⟨N, fun k hk => by
      dsimp only; rw [if_neg (by omega)]; simpa using hδ⟩⟩
  have hfN_kill : (D2.trans (Nat.le_add_right n N)).toFun fN = (D2.obj (n + N)).lmc.alg.zero := by
    apply Subtype.ext; funext k
    rw [D2_trans_apply n (n + N) (Nat.le_add_right n N) fN k]
    dsimp only [fN, D2, BanachAlg.toArensMichael, c0Banach, c0Alg]
    rw [if_neg (by omega)]
  have hfN_zero : (coc.inj n).toFun fN = B.lmc.alg.zero := by
    have h1 := congrArg (fun τ : AMHom (D2.obj n) B => τ.toFun fN) (hcomm_trans (n + N) (Nat.le_add_right n N))
    dsimp only [AMHom.comp] at h1
    rw [hfN_kill, amHom_map_zero] at h1
    exact h1.symm
  have hsub_eq : (coc.inj n).toFun f = (coc.inj n).toFun ((D2.obj n).lmc.alg.sub f fN) := by
    rw [amHom_map_sub, hfN_zero, ralg_sub_zero]
  rw [hsub_eq]
  have hbound := hcont ((D2.obj n).lmc.alg.sub f fN)
  rw [hF_len F] at hbound
  have hnorm_le : c0Norm ((D2.obj n).lmc.alg.sub f fN).1 ≤ ε / (C * (F.length : ℝ) + 1) := by
    apply c0Norm_le; intro k
    dsimp only [RAlg.sub, fN, D2, BanachAlg.toArensMichael, c0Banach, c0Alg]
    by_cases hk : k < N
    · rw [if_pos hk, add_neg_cancel, abs_zero]; exact le_of_lt (div_pos hε hKpos)
    · rw [if_neg hk, neg_zero, add_zero]; exact le_of_lt (hN k (by omega))
  calc (B.lmc.semi j).toFun ((coc.inj n).toFun ((D2.obj n).lmc.alg.sub f fN))
      ≤ C * ((F.length : ℝ) * c0Norm ((D2.obj n).lmc.alg.sub f fN).1) := hbound
    _ = (C * (F.length : ℝ)) * c0Norm ((D2.obj n).lmc.alg.sub f fN).1 := by ring
    _ ≤ (C * (F.length : ℝ) + 1) * c0Norm ((D2.obj n).lmc.alg.sub f fN).1 :=
        mul_le_mul_of_nonneg_right (by linarith) (c0Norm_nonneg ((D2.obj n).lmc.alg.sub f fN).2)
    _ ≤ (C * (F.length : ℝ) + 1) * (ε / (C * (F.length : ℝ) + 1)) :=
        mul_le_mul_of_nonneg_left hnorm_le (le_of_lt hKpos)
    _ = ε := by field_simp

private lemma part3 :
    ∃ (B₁ B₂ : Nat → BanachAlg)
       (D₁ D₂ : SeqDiagram)
       (α : SeqNatTrans D₁ D₂)
       (g h : SeqNatTrans D₂ D₂)
       (C₁ C₂ : ArensMichaelAlg)
       (coc₁ : SeqCocone D₁ C₁)
       (coc₂ : SeqCocone D₂ C₂),
       (∀ n, D₁.obj n = (B₁ n).toArensMichael) ∧
       (∀ n, D₂.obj n = (B₂ n).toArensMichael) ∧
       (∀ n, IsEqualizer (g.app n) (h.app n) (α.app n) ∧ IsMono (α.app n)) ∧
       IsSeqColimit D₁ C₁ coc₁ ∧
       IsSeqColimit D₂ C₂ coc₂ ∧
       (∃ x y : C₁.lmc.alg.Carrier, x ≠ y) ∧
       (∀ x y : C₂.lmc.alg.Carrier, x = y) ∧
       (∀ u : AMHom C₁ C₂,
         (∀ n, AMHom.comp u (coc₁.inj n) = AMHom.comp (coc₂.inj n) (α.app n)) →
         ¬ IsMono u) ∧
       (∃ e₀ : (D₂.obj 0).lmc.alg.Carrier,
         (∀ n : Nat, (D₂.trans (Nat.zero_le n)).toFun e₀ ≠ (D₂.obj n).lmc.alg.zero) ∧
         (∀ (B : ArensMichaelAlg) (coc : SeqCocone D₂ B),
           (coc.inj 0).toFun e₀ = B.lmc.alg.zero)) := by
  let coc₁ : SeqCocone D1 realZeroBanach.toArensMichael :=
    { inj := fun _ => AMHom.id realZeroBanach.toArensMichael
      comm := fun _ => amHom_ext fun _ => rfl }
  let coc₂ : SeqCocone D2 trivialAM :=
    { inj := fun n => zeroHom (D2.obj n) trivialAM
      comm := fun _ => amHom_ext fun _ => rfl }
  refine ⟨fun _ => realZeroBanach, fun _ => c0Banach, D1, D2, alphaNT, gNT, hNT,
    realZeroBanach.toArensMichael, trivialAM, coc₁, coc₂,
    fun _ => rfl, fun _ => rfl, alpha_isEqualizer, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- IsSeqColimit D1 realZeroBanach coc₁
    intro B other
    refine ⟨other.inj 0, fun n => ?_, fun u hu => ?_⟩
    · induction n with
      | zero => exact amHom_ext fun _ => rfl
      | succ k ih =>
        have hc := other.comm k
        have hstep : AMHom.comp (other.inj (k + 1)) (D1.step k) = other.inj (k + 1) := amHom_ext fun _ => rfl
        rw [hstep] at hc
        rw [hc]; exact ih
    · exact (amHom_ext fun _ => rfl).symm.trans (hu 0)
  · -- IsSeqColimit D2 trivialAM coc₂
    intro B other
    refine ⟨zeroHom trivialAM B, fun n => amHom_ext fun f => (D2_cocone_zero other n f).symm,
      fun u _ => amHom_ext fun _ => amHom_map_zero u⟩
  · -- C₁ non-trivial
    exact show ∃ x y : ℝ, x ≠ y from ⟨0, 1, zero_ne_one⟩
  · -- C₂ trivial
    intro x y; cases x; cases y; rfl
  · -- induced u : C₁ → C₂ is not a monomorphism
    intro u _ hmono
    have h01 : AMHom.comp u (zeroHom realZeroBanach.toArensMichael realZeroBanach.toArensMichael) =
        AMHom.comp u (AMHom.id realZeroBanach.toArensMichael) := amHom_ext fun _ => rfl
    have heq := hmono realZeroBanach.toArensMichael _ _ h01
    have hval := congrArg (fun τ : AMHom realZeroBanach.toArensMichael realZeroBanach.toArensMichael => τ.toFun (1 : ℝ)) heq
    exact zero_ne_one (show (0 : ℝ) = 1 from hval)
  · -- e₀ ∈ D₂(0) non-zero at all stages n, yet annihilated by every Arens-Michael cocone
    let e₀ : (D2.obj 0).lmc.alg.Carrier := ⟨fun k => (1 : ℝ) / ((k + 0 + 1 : Nat) : ℝ), inv_c0 0⟩
    refine ⟨e₀, fun n h0 => ?_, fun B coc => D2_cocone_zero coc 0 e₀⟩
    have hval := congrFun (congrArg Subtype.val h0) 0
    rw [D2_trans_apply 0 n (Nat.zero_le n) e₀ 0] at hval
    dsimp only [e₀, D2, BanachAlg.toArensMichael, c0Banach, c0Alg] at hval
    have hpos : (0 : ℝ) < (1 : ℝ) / ((0 + (n - 0) + 0 + 1 : Nat) : ℝ) := by positivity
    linarith

end OMA.P_mo_75007

theorem OMA.solution : type_of% @OMA.S_mo_75007.main :=
  ⟨fun {_} F => OMA.P_mo_75007.hasSmallProduct F,
   fun {_ _} f g => OMA.P_mo_75007.hasEqualizer f g,
   OMA.P_mo_75007.part3⟩
