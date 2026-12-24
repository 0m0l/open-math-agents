import OMAStatements.S_mo_389132
import Mathlib

-- Problem: mo-389132
-- Upstream: https://mathoverflow.net/questions/389132
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_389132
open OMA.S_mo_389132

variable (M : HAModel)

lemma predEx (a : M.carrier) : a = M.zero ∨ ∃ b, a = M.succ b := by
  let φ : ArithFormula := .or (.eq (.var 0) .zero)
    (.ex 1 (.eq (.var 0) (.succ (.var 1))))
  have h := M.ind φ 0 (fun _ => M.zero)
  simp [φ, ArithStruct.Sat, ArithStruct.evalTerm, updateEnv] at h
  exact h a

lemma zeroAdd (a : M.carrier) : M.add M.zero a = a := by
  have h := M.ind (.eq (.add .zero (.var 0)) (.var 0)) 0 (fun _ => M.zero)
  simp only [ArithStruct.Sat, ArithStruct.evalTerm, updateEnv, ite_true] at h
  exact h (M.add_zero _) (fun x ih => by rw [M.add_succ, ih]) a

lemma succAdd (a b : M.carrier) : M.add (M.succ a) b = M.succ (M.add a b) := by
  have h := M.ind (.eq (.add (.succ (.var 1)) (.var 0))
    (.succ (.add (.var 1) (.var 0)))) 0 (fun _ => a)
  simp [ArithStruct.Sat, ArithStruct.evalTerm, updateEnv, M.add_zero] at h
  exact h (fun x ih => by rw [M.add_succ, ih, M.add_succ]) b

lemma above (n : ℕ) (a : M.carrier) (ha : ¬ M.toArithStruct.isStd a) :
    M.toArithStruct.lt (M.toArithStruct.numeral n) a := by
  induction n generalizing a with
  | zero =>
    rcases predEx M a with rfl | ⟨b, rfl⟩
    · exact (ha ⟨0, rfl⟩).elim
    exact ⟨b, zeroAdd M _⟩
  | succ n ih =>
    rcases predEx M a with rfl | ⟨b, rfl⟩
    · exact (ha ⟨0, rfl⟩).elim
    obtain ⟨z, hz⟩ := ih b (by
      rintro ⟨k, rfl⟩
      exact ha ⟨k+1, rfl⟩)
    exact ⟨z, (succAdd M _ _).trans (congrArg M.succ hz)⟩

lemma sep :
    (∀ n : ℕ, ¬ (insepA n ∧ insepB n)) ∧
      ¬ ∃ f : ℕ → Bool, Computable f ∧
        (∀ n : ℕ, insepA n → f n = true) ∧ (∀ n : ℕ, insepB n → f n = false) := by
  constructor
  · rintro n ⟨ha, hb⟩
    exact Nat.zero_ne_one (Part.some_injective (ha.symm.trans hb))
  rintro ⟨f, hf, ha, hb⟩
  have hg : Computable (fun n => bif f n then (1 : ℕ) else 0) :=
    hf.cond (Computable.const _) (Computable.const _)
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hg)
  let n := Encodable.encode c
  have hn : Nat.Partrec.Code.ofNatCode n = c := Denumerable.ofNat_encode c
  have he : (Nat.Partrec.Code.ofNatCode n).eval n =
      Part.some (bif f n then 1 else 0) := by rw [hn]; exact congrFun hc n
  cases h : f n with
  | false => exact Bool.false_ne_true (h.symm.trans (ha n (by rw [h] at he; exact he)))
  | true => exact Bool.false_ne_true ((hb n (by rw [h] at he; exact he)).symm.trans h)

lemma noCT (h : ChurchThesis0) : False := by
  obtain ⟨f, hf, hs⟩ := h (fun n b => b = true ↔ insepA n) (by
    intro n
    by_cases hn : insepA n
    · exact ⟨true, by simp [hn]⟩
    · exact ⟨false, by simp [hn]⟩)
  refine sep.2 ⟨f, hf, fun n => (hs n).mpr, ?_⟩
  intro n hn
  cases he : f n with
  | false => rfl
  | true => exact (sep.1 n ⟨(hs n).mp he, hn⟩).elim

abbrev num := M.toArithStruct.numeral

lemma plus (m n : ℕ) : M.add (num M m) (num M n) = num M (m+n) := by
  induction n with
  | zero => exact M.add_zero _
  | succ n ih => exact (M.add_succ _ _).trans (congrArg M.succ ih)

lemma times (m n : ℕ) : M.mul (num M m) (num M n) = num M (m*n) := by
  induction n with
  | zero => exact M.mul_zero _
  | succ n ih =>
    rw [Nat.mul_succ, ← plus M (m*n) m, ← ih]
    exact M.mul_succ _ _

lemma inj : Function.Injective (num M) := by
  intro m n
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => exact fun _ => rfl
    | succ n => exact fun h => (M.succ_ne_zero _ h.symm).elim
  | succ m ih =>
    cases n with
    | zero => exact fun h => (M.succ_ne_zero _ h).elim
    | succ n => exact fun h => congrArg Nat.succ (ih (M.succ_inj _ _ h))

lemma splitSum (x y : M.carrier) (n : ℕ) (h : M.add x y = num M n) :
    ∃ i j : ℕ, x = num M i ∧ y = num M j ∧ i+j = n := by
  induction n generalizing y with
  | zero =>
    rcases predEx M y with rfl | ⟨z, rfl⟩
    · exact ⟨0, 0, (M.add_zero x).symm.trans h, rfl, rfl⟩
    rw [M.add_succ] at h
    exact (M.succ_ne_zero _ h).elim
  | succ n ih =>
    rcases predEx M y with rfl | ⟨z, rfl⟩
    · exact ⟨n+1, 0, (M.add_zero x).symm.trans h, rfl, rfl⟩
    rw [M.add_succ] at h
    obtain ⟨i, j, hx, hz, he⟩ := ih z (M.succ_inj _ _ h)
    exact ⟨i, j+1, hx, congrArg M.succ hz, congrArg Nat.succ he⟩

lemma lower (x : M.carrier) (n : ℕ) :
    M.toArithStruct.lt x (num M n) ↔ ∃ i : ℕ, x = num M i ∧ stdStruct.lt i n := by
  constructor
  · rintro ⟨z, hz⟩
    rw [M.add_succ] at hz
    cases n with
    | zero => exact (M.succ_ne_zero _ hz).elim
    | succ n =>
      obtain ⟨i,j,hx,_,he⟩ := splitSum M x z n (M.succ_inj _ _ hz)
      exact ⟨i,hx,j,congrArg Nat.succ he⟩
  rintro ⟨i,rfl,j,hj⟩
  exact ⟨num M j, (plus M i (Nat.succ j)).trans (congrArg (num M) hj)⟩

lemma term (ρ : ℕ → ℕ) (t : ArithTerm) :
    M.toArithStruct.evalTerm (fun k => num M (ρ k)) t =
    num M (stdStruct.evalTerm ρ t) := by
  induction t with
  | var | zero => rfl
  | succ t ih => exact congrArg M.succ ih
  | add s t hs ht =>
    rw [ArithStruct.evalTerm, hs, ht]
    exact plus M _ _
  | mul s t hs ht =>
    rw [ArithStruct.evalTerm, hs, ht]
    exact times M _ _

lemma avoid (S : ArithStruct) (ρ : ℕ → S.carrier) (v : ℕ) (x : S.carrier)
    (t : ArithTerm) (h : termAvoids v t) :
    S.evalTerm (updateEnv ρ v x) t = S.evalTerm ρ t := by
  induction t with
  | var k => exact if_neg (show k ≠ v from h)
  | zero => rfl
  | succ t ih => exact congrArg S.succ (ih h)
  | add s t hs ht => exact congrArg₂ S.add (hs h.1) (ht h.2)
  | mul s t hs ht => exact congrArg₂ S.mul (hs h.1) (ht h.2)

lemma bound (S : ArithStruct) (ρ : ℕ → S.carrier) (v z : ℕ) (t : ArithTerm)
    (hne : v ≠ z) (hz : termAvoids z t) (hv : termAvoids v t) (x : S.carrier) :
    S.Sat (updateEnv ρ v x) (.ex z (.eq (.add (.var v) (.succ (.var z))) t)) ↔
    S.lt x (S.evalTerm ρ t) := by
  simp only [ArithStruct.Sat, ArithStruct.evalTerm, avoid S _ z _ t hz,
    avoid S _ v _ t hv, ArithStruct.lt]
  simp [updateEnv, hne]

lemma upd (ρ : ℕ → ℕ) (v i : ℕ) :
    updateEnv (fun k => num M (ρ k)) v (num M i) =
    fun k => num M (updateEnv ρ v i k) := by
  funext k
  by_cases h : k = v <;> simp [updateEnv, h]

lemma delta {φ : ArithFormula} (h : IsDelta0 φ) (ρ : ℕ → ℕ) :
    stdStruct.Sat ρ φ ↔ M.toArithStruct.Sat (fun k => num M (ρ k)) φ := by
  induction h generalizing ρ with
  | eq s t =>
    erw [ArithStruct.Sat, ArithStruct.Sat, term, term]
    exact (inj M).eq_iff.symm
  | bot => exact Iff.rfl
  | imp _ _ ha hb => exact imp_congr (ha ρ) (hb ρ)
  | and _ _ ha hb => exact and_congr (ha ρ) (hb ρ)
  | or _ _ ha hb => exact or_congr (ha ρ) (hb ρ)
  | @ball v z t φ hne hz hv _ ih =>
    simp only [ArithStruct.Sat, ArithStruct.evalTerm] at *
    constructor
    · intro x y hy
      have hy' := (bound M.toArithStruct (fun k => num M (ρ k)) v z t hne hz hv y).mp hy
      erw [term, lower] at hy'
      obtain ⟨i,rfl,hi⟩ := hy'
      erw [upd]
      exact (ih _).mp (x i ((bound stdStruct ρ v z t hne hz hv i).mpr hi))
    · intro x i hi
      have hi' := (bound stdStruct ρ v z t hne hz hv i).mp hi
      apply (ih (updateEnv ρ v i)).mpr
      erw [← upd]
      apply x
      apply (bound _ _ v z t hne hz hv _).mpr
      erw [term, lower]
      exact ⟨i,rfl,hi'⟩
  | @bex v z t φ hne hz hv _ ih =>
    erw [ArithStruct.Sat, ArithStruct.Sat]
    constructor
    · rintro ⟨i, hi⟩
      erw [ArithStruct.Sat, bound _ _ v z t hne hz hv] at hi
      refine ⟨num M i, ?_⟩
      erw [ArithStruct.Sat, bound _ _ v z t hne hz hv, term, lower, upd]
      exact ⟨⟨i,rfl,hi.1⟩, (ih _).mp hi.2⟩
    · rintro ⟨y, hy⟩
      erw [ArithStruct.Sat, bound _ _ v z t hne hz hv, term, lower] at hy
      obtain ⟨⟨i,rfl,hi⟩,hp⟩ := hy
      erw [upd] at hp
      refine ⟨i, ?_⟩
      erw [ArithStruct.Sat, bound _ _ v z t hne hz hv]
      exact ⟨hi, (ih _).mpr hp⟩

lemma sigmaUp {φ : ArithFormula} (h : IsSigma1 φ) (ρ : ℕ → ℕ) :
    stdStruct.Sat ρ φ → M.toArithStruct.Sat (fun k => num M (ρ k)) φ := by
  induction h generalizing ρ with
  | delta0 hd => exact (delta M hd ρ).mp
  | and _ _ ha hb =>
    erw [ArithStruct.Sat, ArithStruct.Sat]
    exact And.imp (ha ρ) (hb ρ)
  | or _ _ ha hb =>
    erw [ArithStruct.Sat, ArithStruct.Sat]
    exact Or.imp (ha ρ) (hb ρ)
  | ex v _ ih =>
    erw [ArithStruct.Sat, ArithStruct.Sat]
    rintro ⟨i, hi⟩
    refine ⟨num M i, ?_⟩
    erw [upd]
    exact ih _ hi

end OMA.Aux_mo_389132

open OMA.Aux_mo_389132 in
theorem OMA.solution : type_of% @OMA.S_mo_389132.main := by
  refine ⟨fun M a h n => above M n a h, ?_, sep, fun M _ ρ h => sigmaUp M h ρ,
    fun h => (noCT h).elim, fun h => (noCT h).elim⟩
  intro M φ v ρ x hn
  exact hn (fun _ _ => Classical.em _)
