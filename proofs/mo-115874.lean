import OMAStatements.S_mo_115874
import Mathlib

-- Problem: mo-115874
-- Upstream: https://mathoverflow.net/questions/115874
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_115874
namespace OMA.Aux_mo_115874

noncomputable instance objField (L : FieldObj) : Field L.Carrier :=
  letI : Add L.Carrier := ⟨L.add⟩
  letI : Mul L.Carrier := ⟨L.mul⟩
  letI : Neg L.Carrier := ⟨L.neg⟩
  letI : Inv L.Carrier := ⟨L.inv⟩
  letI : Zero L.Carrier := ⟨L.zero⟩
  letI : One L.Carrier := ⟨L.one⟩
  Field.ofMinimalAxioms _ L.add_assoc L.zero_add
    (fun a => (L.add_comm _ _).trans (L.add_neg a)) L.mul_assoc L.mul_comm
    L.one_mul L.mul_inv_cancel L.inv_zero L.left_distrib ⟨_, _, L.zero_ne_one⟩

variable {K : FrobField} {I : Type}

lemma power (L : FieldObj) (x : L.Carrier) (n : ℕ) : fpow L x n = x ^ n := by
  induction n with
  | zero => exact (pow_zero x).symm
  | succ n ih => rw [fpow, ih, pow_succ]; rfl

lemma it (i : ℕ) (u : K.field.Carrier) : iterFrob K i u = u ^ (K.q ^ i) := by
  induction i with
  | zero => simp [iterFrob]
  | succ i ih => rw [iterFrob, frob, power, ih, pow_succ K.q, pow_mul]

noncomputable def T (K : FrobField) (u : K.field.Carrier) (i : ℕ)
    (x : K.field.Carrier) := u * (x * (iterFrob K i u)⁻¹)

lemma comp (u v : K.field.Carrier) (i : ℕ) (x : K.field.Carrier) :
    T K u i (T K v i x) = T K (u*v) i x := by
  simp only [T, it, mul_pow, mul_inv_rev]
  ac_rfl

lemma ident (i : ℕ) (x : K.field.Carrier) : T K 1 i x = x := by
  simp [T, it]

lemma undo {u : K.field.Carrier} (h : u ≠ 0) (i : ℕ) (x : K.field.Carrier) :
    T K u⁻¹ i (T K u i x) = x := by
  rw [comp, inv_mul_cancel₀ h, ident]

lemma nz (s : FieldAut K) {u : K.field.Carrier} (h : u ≠ 0) : s.toFun u ≠ 0 := by
  intro e
  exact h ((Function.LeftInverse.injective s.left_inv) (e.trans s.map_zero.symm))

lemma equivT (s : FieldAut K) (u : K.field.Carrier) (i : ℕ) (x : K.field.Carrier) :
    s.toFun (T K u i x) = T K (s.toFun u) i (s.toFun x) := by
  have hp (n : ℕ) : s.toFun (fpow K.field u n) = fpow K.field (s.toFun u) n := by
    induction n with
    | zero => exact s.map_one
    | succ n ih => rw [fpow, s.map_mul, ih, fpow]
  change s.toFun (K.field.mul u (K.field.mul x (K.field.inv (iterFrob K i u)))) = _
  rw [s.map_mul, s.map_mul, s.map_inv, it, ← power, hp, power, ← it]
  rfl

def model (φ : DrinfeldFamily K I) (u : K.field.Carrier) (hu : u ≠ 0) :
    DrinfeldFamily K I where
  phi a := conjTwistPoly K u (φ.phi a)
  deg := φ.deg
  lead_ne_zero a := by
    change T K u _ _ ≠ 0
    unfold T
    rw [it]
    exact mul_ne_zero hu (mul_ne_zero (φ.lead_ne_zero a) (inv_ne_zero (pow_ne_zero _ hu)))
  coeff_gt_deg a i h := by
    dsimp [conjTwistPoly]
    rw [φ.coeff_gt_deg a i h, K.field.zero_mul, K.field.mul_zero]

lemma recover {φ ψ : DrinfeldFamily K I} {w : K.field.Carrier} (s : FieldAut K)
    (iso : IsIsoDrinfeld K φ ψ w)
    (fix : ∀ a i, s.toFun ((ψ.phi a).coeff i) = (ψ.phi a).coeff i) (a : I) (i : ℕ) :
    s.toFun ((φ.phi a).coeff i) = T K ((s.toFun w)⁻¹ * w) i ((φ.phi a).coeff i) := by
  have e := fix a i
  rw [iso.2 a i] at e
  change s.toFun (T K w i ((φ.phi a).coeff i)) = T K w i _ at e
  rw [equivT] at e
  rw [← comp, ← e, undo (nz s iso.1)]

lemma obstruction {φ ψ : DrinfeldFamily K I} {w : K.field.Carrier}
    {G : FieldAut K → Prop} (iso : IsIsoDrinfeld K φ ψ w)
    (hw : IsFixedField K G w) (h : IsDefinedOver K (IsFixedField K G) ψ) :
    IsDefinedOver K (IsFixedField K G) φ := by
  intro a i s hs
  rw [recover s iso (fun b j => h b j s hs), hw s hs, inv_mul_cancel₀ iso.1, ident]

lemma sums (q d : ℕ) (hq : 2 ≤ q) (hd : 1 ≤ d) :
    (q - 1) * geomSum q d = q ^ d - 1 ∧
    (geomSum q d = 1 ↔ d = 1) ∧ (2 ≤ d → 1 < geomSum q d) := by
  have eq (n : ℕ) : (q - 1) * geomSum q n + 1 = q ^ n := by
    induction n with
    | zero => simp [geomSum]
    | succ n ih =>
      rw [geomSum, mul_add, pow_succ]
      have h : q - 1 + 1 = q := by omega
      nlinarith [congrArg (fun t => t * q ^ n) h]
  have gt (n : ℕ) : 1 < geomSum q (n+2) := by
    rw [geomSum, geomSum]
    have h : 0 < q ^ n := by positivity
    have j : 0 < q ^ (n+1) := by positivity
    omega
  refine ⟨by have := eq d; omega, ?_⟩
  match d with
  | 0 => omega
  | 1 => simp [geomSum]
  | n+2 => have := gt n; omega

noncomputable section
abbrev E := GaloisField 2 6

def L : FieldObj where
  Carrier := E
  zero := 0
  one := 1
  add := (· + ·)
  neg := Neg.neg
  mul := (· * ·)
  inv := Inv.inv
  zero_ne_one := zero_ne_one
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_neg := add_neg_cancel
  mul_assoc := mul_assoc
  mul_comm := mul_comm
  one_mul := one_mul
  zero_mul := zero_mul
  mul_zero := mul_zero
  left_distrib := mul_add
  mul_inv_cancel := fun _ h => mul_inv_cancel₀ h
  inv_zero := inv_zero

def B : FrobField where
  field := L
  q := 2
  q_ge_two := le_rfl
  frob_add := by
    intro (a : E) (b : E)
    change ((1 : E) * (a + b)) * (a + b) = (1 * a) * a + (1 * b) * b
    simpa [frobenius_def, sq] using (map_add (frobenius E 2) a b)

def s4 : FieldAut B :=
  let e := (frobeniusEquiv E 2).trans (frobeniusEquiv E 2)
  ⟨e, e.symm, e.symm_apply_apply, e.apply_symm_apply, map_zero e, map_one e,
   map_add e, map_mul e, map_inv₀ e⟩

lemma fourth (x : E) : s4.toFun x = x ^ 4 := by
  change (x ^ 2) ^ 2 = x ^ 4
  rw [← pow_mul]

lemma iterFour (x : E) : iterFrob B 2 x = x ^ 4 := by
  change (1 : E) * (1 * x * x) * (1 * x * x) = x ^ 4
  ring

def base : DrinfeldFamily B Unit where
  deg _ := 2
  phi _ := {
    coeff := fun i => if i = 2 then B.field.one else B.field.zero
    bound := 3
    coeff_ge := by intro i hi; exact if_neg (by omega) }
  lead_ne_zero _ := B.field.zero_ne_one.symm
  coeff_gt_deg _ i hi := if_neg (by omega)

lemma gen : ∃ x : E, x ≠ 0 ∧ x ^ 9 ≠ 1 := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic Eˣ)
  rw [Nat.card_units, GaloisField.card 2 6 (by decide)] at hg
  refine ⟨g, g.ne_zero, fun h => ?_⟩
  have he : g ^ 9 = 1 := Units.ext (by simpa using h)
  have := orderOf_dvd_of_pow_eq_one he
  rw [hg] at this
  exact (by decide : ¬ (2 ^ 6 - 1 : ℕ) ∣ 9) this

lemma moved (x : E) (hx : x ≠ 0) (hn : x ^ 9 ≠ 1) :
    ¬ IsDefinedOver B (IsFixedField B (· = s4)) (model base x hx) := by
  intro h
  have e := h () 2 s4 rfl
  change s4.toFun (x * ((1 : E) * (show E from iterFrob B 2 x)⁻¹)) = x * ((1 : E) * (show E from iterFrob B 2 x)⁻¹) at e
  rw [iterFour, fourth] at e
  change (x * (1 * (x ^ 4)⁻¹)) ^ 4 = x * (1 * (x ^ 4)⁻¹) at e
  have t : x * (1 * (x ^ 4)⁻¹) = (x ^ 3)⁻¹ := by field_simp
  rw [t, inv_pow, inv_inj, ← pow_mul] at e
  apply hn
  apply mul_right_cancel₀ (pow_ne_zero 3 hx)
  rw [one_mul, ← pow_add]
  exact e
end
end OMA.Aux_mo_115874

open OMA.Aux_mo_115874

theorem OMA.solution : type_of% @OMA.S_mo_115874.main := by
  refine ⟨⟨fun K f i => ident (K := K) i (f.coeff i),
    fun K u v f _ _ i => comp (K := K) u v i (f.coeff i), ?_, ?_, sums⟩, ?_, ?_⟩
  · intro K I d s φ u norm hu fix
    refine ⟨hu, fun a => ?_⟩
    have add (m n : ℕ) : iterFrob K (m+n) u = iterFrob K n (iterFrob K m u) := by
      rw [it, it, it, pow_add, pow_mul]
    have mult (n : ℕ) : iterFrob K (d*n) u = u := by
      induction n with
      | zero => simp [iterFrob]
      | succ n ih => rw [Nat.mul_succ, add, ih, fix]
    obtain ⟨n, hn⟩ := norm.1 a
    change T K u (φ.deg a) ((φ.phi a).coeff (φ.deg a)) = _
    unfold T
    rw [norm.2 a, hn, mult, mul_left_comm, mul_inv_cancel₀ hu, mul_one]
  · intro K I φ u h aut
    obtain ⟨a, ha⟩ := h
    have e := aut.2 a 1
    change (φ.phi a).coeff 1 = u * ((φ.phi a).coeff 1 * (frob K u)⁻¹) at e
    have hf : frob K u ≠ 0 := by rw [frob, power]; exact pow_ne_zero _ aut.1
    rw [← mul_assoc, ← div_eq_mul_inv, eq_div_iff hf, mul_comm u] at e
    exact mul_left_cancel₀ ha e
  · intro K G I d s φ c _ iso
    refine ⟨?_, ?_, ?_⟩
    · intro u hu cob
      refine ⟨model φ u⁻¹ (inv_ne_zero hu), ⟨inv_ne_zero hu, fun _ _ => rfl⟩, ?_⟩
      intro a i σ hs
      have e := (iso σ hs).2 a i
      change σ.toFun ((φ.phi a).coeff i) = T K (c σ hs) i ((φ.phi a).coeff i) at e
      change σ.toFun (T K u⁻¹ i ((φ.phi a).coeff i)) = T K u⁻¹ i _
      have hi : σ.toFun u⁻¹ = (σ.toFun u)⁻¹ := σ.map_inv u
      rw [equivT, hi, e, ← cob σ hs]
      change T K (σ.toFun u)⁻¹ i (T K (σ.toFun u * u⁻¹) i _) = _
      rw [← comp, undo (nz σ hu)]
    · rintro ⟨σ, hs, h⟩
      have bad : ¬ IsDefinedOver K (IsFixedField K G) φ :=
        fun defn => h (fun a i => defn a i σ hs)
      exact ⟨bad, fun fixed v ψ hv j e => bad (obstruction j (fixed v hv) e)⟩
    · intro w ψ τ j h
      exact ⟨(τ.toFun w)⁻¹ * w, mul_ne_zero (inv_ne_zero (nz τ j.1)) j.1,
        recover τ j h⟩
  · obtain ⟨x, hx, hn⟩ := gen
    let φ := model base x hx
    refine ⟨B, (· = s4), Unit, fun a => (φ.phi a).coeff (φ.deg a), φ, base,
      B.field.inv x, rfl, ⟨fun _ => dvd_refl 2, fun _ => rfl⟩,
      ⟨inv_ne_zero (show (show B.field.Carrier from x) ≠ 0 from hx), ?_⟩,
      ?_, moved x hx hn, ?_⟩
    · intro a i
      exact (undo (K := B) (u := x) hx i ((base.phi a).coeff i)).symm
    · rintro a i σ rfl
      change s4.toFun (if i = 2 then B.field.one else B.field.zero) = (if i = 2 then B.field.one else B.field.zero)
      split
      · exact s4.map_one
      · exact s4.map_zero
    · intro v ψ hv j h
      apply moved x hx hn
      refine obstruction j ?_ h
      rintro σ rfl
      exact (fourth v).trans ((iterFour v).symm.trans hv)
