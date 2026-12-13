import OMAStatements.S_mo_206438
import Mathlib

-- Problem: mo-206438
-- Upstream: https://mathoverflow.net/questions/206438
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_206438
namespace OMA.Aux_mo_206438

variable {G K V W : Type} {A : GroupData G} {F : FieldData K}

lemma cancel (M : GModule A F V) {a : K} (ha : a ≠ F.zero) {v : V}
    (h : M.smul a v = M.vzero) : v = M.vzero := by
  have e := congrArg (M.smul (F.inv a)) h
  rwa [← M.smul_assoc, F.mul_comm, F.mul_inv_cancel _ ha, M.smul_one, M.smul_zero_vec] at e

lemma vanish (M : GModule A F V) (N : GModule A F W) (Z : G → Prop) (a b : G → K)
    (h : HasCentralCharOn M Z a) (k : HasCentralCharOn N Z b)
    (e : ∃ z, Z z ∧ a z ≠ b z) (f : GHom M N) (v : V) : f.toFun v = N.vzero := by
  obtain ⟨z,hz,hn⟩ := e
  have t := f.map_act z v
  rw [h z hz, k z hz, f.map_smul] at t
  apply cancel N (a := F.add (F.neg (b z)) (a z))
  · intro he
    apply hn
    have u := congrArg (F.add (b z)) he
    rwa [← F.add_assoc, F.add_comm (b z), F.add_left_neg, F.zero_add, F.add_zero] at u
  · rw [N.add_smul, t, ← N.add_smul, F.add_left_neg, N.smul_zero_scalar]

lemma jordan (M : GModule A F V) (φ : AdditiveChar A F) (Z : G → Prop) (χ : G → K)
    (h : HasCentralCharOn M Z χ) {z : G} (hz : Z z) (hc : χ z ≠ F.zero)
    (x : V × V) (hx : x.2 ≠ M.vzero)
    (e : (jordanExt M φ).act z x = (jordanExt M φ).smul (χ z) x) :
    φ.toFun z = F.zero := by
  have t := congrArg Prod.fst e
  dsimp only [jordanExt] at t
  rw [h z hz, h z hz] at t
  have u := congrArg (M.vadd (M.vneg (M.smul (χ z) x.1))) t
  rw [← M.vadd_assoc, M.vadd_left_neg, M.vzero_add] at u
  by_contra hn
  exact hx (cancel M hc (cancel M hn u))

lemma succCast (F : FieldData K) (i : ℤ) :
    intCastK F (i + 1) = F.add (intCastK F i) F.one := by
  cases i with
  | ofNat n => rfl
  | negSucc n =>
    have t : F.add (intCastK F (Int.negSucc n + 1)) (natCastK F n) = F.zero := by
      cases n with
      | zero => exact F.zero_add _
      | succ m => exact F.add_left_neg _
    have u : F.add (F.add (intCastK F (Int.negSucc n)) F.one) (natCastK F n) = F.zero := by
      rw [F.add_assoc, F.add_comm F.one]
      exact F.add_left_neg _
    have v := congrArg (fun x => F.add x (F.neg (natCastK F n))) (t.trans u.symm)
    rwa [F.add_assoc, F.add_assoc, F.add_comm (natCastK F n), F.add_left_neg,
      F.add_zero, F.add_zero] at v

lemma castAdd (F : FieldData K) (i j : ℤ) :
    intCastK F (i+j) = F.add (intCastK F i) (intCastK F j) := by
  induction j using Int.induction_on with
  | zero => rw [add_zero]; exact (F.add_zero _).symm
  | succ n ih => rw [← add_assoc, succCast, ih, succCast, F.add_assoc]
  | pred n ih =>
    have t : F.add (intCastK F (i + (-(n : ℤ) - 1))) F.one =
        F.add (F.add (intCastK F i) (intCastK F (-(n : ℤ) - 1))) F.one := by
      rw [← succCast, add_assoc, sub_add_cancel, ih, F.add_assoc, ← succCast, sub_add_cancel]
    have v := congrArg (fun x => F.add x (F.neg F.one)) t
    simp only [F.add_assoc, F.add_comm F.one (F.neg F.one), F.add_left_neg, F.add_zero] at v
    simpa only [F.add_assoc] using v

lemma basis (F : FieldData K) {n : ℕ} (j k : Fin n) :
    znCoordChar F j (znBasis k) = if j.val = k.val then F.one else F.zero := by
  unfold znCoordChar znBasis
  split
  · exact F.zero_add _
  · rfl

lemma delta (F : FieldData K) (a : K) (k n : ℕ) :
    kFinSum F (fun i : Fin n => if i.val = k then a else F.zero) =
      if k < n then a else F.zero := by
  induction n with
  | zero => simp [kFinSum]
  | succ n ih =>
    rw [kFinSum]
    dsimp only
    rw [ih]
    split_ifs <;> first | omega | exact F.add_zero _ | exact F.zero_add _

lemma splitSum (f g : ℕ → ℕ) (m : ℕ) :
    natSumIncl (fun q => f q + g q) m = natSumIncl f m + natSumIncl g m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [natSumIncl, ih, natSumIncl, natSumIncl]; omega

lemma shiftSum (f : ℕ → ℕ) (m : ℕ) :
    natSumIncl f (m+1) = f 0 + natSumIncl (fun q => f (q+1)) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [natSumIncl, ih, natSumIncl, add_assoc]

lemma step (d : ℕ → ℕ) (n m : ℕ) :
    kunnethDim d (n+1) (m+1) = kunnethDim d n (m+1) + kunnethDim d n m := by
  unfold kunnethDim
  rw [shiftSum, shiftSum (fun q => binom n q * d (m+1-q))]
  simp only [binom, Nat.succ_sub_succ_eq_sub, add_mul]
  rw [splitSum]
  omega

lemma base (d : ℕ → ℕ) (m : ℕ) : kunnethDim d 0 m = d m := by
  have t (k : ℕ) : natSumIncl (fun _ => 0) k = 0 := by
    induction k <;> simp_all [natSumIncl]
  cases m with
  | zero => simp [kunnethDim, natSumIncl, binom]
  | succ m => simp [kunnethDim, shiftSum, binom, t]

lemma deg (d : ℕ → ℕ) (n : ℕ) : kunnethDim d n 0 = d 0 := by
  simp [kunnethDim, natSumIncl, binom]

lemma support (d : ℕ → ℕ) (D : ℕ) (h : ∀ p, D < p → d p = 0)
    (n m : ℕ) (hm : D+n < m) : kunnethDim d n m = 0 := by
  induction n generalizing m with
  | zero => rw [base, h m (by omega)]
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => rw [step, ih _ (by omega), ih _ (by omega), add_zero]

lemma total (d : ℕ → ℕ) (n k : ℕ) :
    natSumIncl (kunnethDim d (n+1)) (k+1) =
      2 * natSumIncl (kunnethDim d n) k + kunnethDim d n (k+1) := by
  induction k with
  | zero => simp only [natSumIncl, step, deg]; omega
  | succ k ih => rw [natSumIncl, ih, step, natSumIncl]; omega

lemma alt (d : ℕ → ℕ) (n k : ℕ) :
    intAltSum (kunnethDim d (n+1)) k = altSign k * (kunnethDim d n k : ℤ) := by
  induction k with
  | zero => simp [intAltSum, deg, altSign]
  | succ k ih =>
    have e : altSign (k+1) = -altSign k := by
      unfold altSign
      split_ifs <;> omega
    rw [intAltSum, ih, step, e, Nat.cast_add]
    ring

end OMA.Aux_mo_206438

open OMA.Aux_mo_206438

theorem OMA.solution : type_of% @OMA.S_mo_206438.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact @vanish
  · intro G K W A F P N Z a b h k e i
    exact vanish (P.mod i) N Z a b (h i) k e
  · intro G K V A F M η Z χ h z hz v
    dsimp only [twistMod]
    rw [h z hz, M.smul_assoc]
  · intro G K V W A F M N η
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  · intro G K V A F M φ
    exact ⟨fun _ => rfl, fun _ _ e => congrArg Prod.fst e, fun v => ⟨(v,v), rfl⟩⟩
  · intro G K V A F M φ Z χ h hc hv
    obtain ⟨v,hv⟩ := hv
    constructor
    · intro e z hz
      exact jordan M φ Z χ h hz (hc z hz) (v,v) hv (e z hz _)
    · intro e z hz x
      dsimp only [jordanExt]
      rw [h z hz, h z hz, e z hz, M.smul_zero_scalar, M.vadd_zero]
  · intro G K V A F M φ Z χ h hv hz hs
    obtain ⟨v,hv⟩ := hv
    obtain ⟨z,hz,hc,hp⟩ := hz
    obtain ⟨s,hs⟩ := hs
    apply hp
    apply jordan M φ Z χ h hz hc (s.toFun v)
    · have e : (s.toFun v).2 = v := hs v
      rwa [e]
    · rw [← s.map_act, h z hz, s.map_smul]
  · intro K F n
    constructor
    · intro j
      exact ⟨rfl, fun a b => castAdd F (a j) (b j), basis F j⟩
    · intro c h j
      specialize h (znBasis j)
      have e : (fun i : Fin n => F.mul (c i) (znCoordChar F i (znBasis j))) =
          fun i => if i.val = j.val then c j else F.zero := by
        funext i
        rw [basis]
        split
        · next he => rw [Fin.ext he, F.mul_one]
        · exact F.mul_zero _
      rwa [e, delta, if_pos j.isLt] at h
  · exact deg
  · intro d n
    induction n with
    | zero => simp [base]
    | succ n ih => rw [step, ih, deg, Nat.succ_mul, add_assoc]
  · intro d n D h
    induction n with
    | zero => simp [base]
    | succ n ih =>
      rw [Nat.add_succ D n, total, support d D h n _ (by omega), add_zero, ih, pow_succ]
      ring
  · intro d n D hn h
    cases n with
    | zero => omega
    | succ n => rw [alt, support d D h n _ (by omega), Nat.cast_zero, mul_zero]
