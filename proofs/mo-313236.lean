import OMAStatements.S_mo_313236
import Mathlib

-- Problem: mo-313236
-- Upstream: https://mathoverflow.net/questions/313236
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_313236
open OMA.S_mo_313236
open scoped unitInterval

def D (b : Bool) := {x : I // b = true ∨ x = 0}
instance (b : Bool) : TopologicalSpace (D b) := instTopologicalSpaceSubtype
instance (b : Bool) : T2Space (D b) := by unfold D; infer_instance
instance (b : Bool) : CompactSpace (D b) := by
  apply isCompact_iff_compactSpace.mp
  exact (IsClosed.union (isClosed_const) (isClosed_eq continuous_id continuous_const)).isCompact

def r (b : Bool) : C(I, D b) where
  toFun x := ⟨if b then x else 0, by cases b <;> simp⟩
  continuous_toFun := by cases b <;> apply Continuous.subtype_mk <;> simp <;> fun_prop

lemma rid {b : Bool} (x : D b) : r b x.1 = x := by
  apply Subtype.ext
  change (if b then x.1 else 0) = x.1
  split
  · rfl
  · exact (x.2.resolve_left (by assumption)).symm

def curve (a b : Bool) : C(D a × I, D b) :=
  ⟨fun p => r b (p.1.1 * (p.2 * unitInterval.symm p.2)), by
    unfold D
    fun_prop⟩

def E (a : ℕ → Bool) : Prespectrum where
  space n := D (a n)
  top _ := inferInstance
  compact _ := inferInstance
  t2 _ := inferInstance
  base n := r (a n) 0
  adj n := ⟨fun x => ⟨(curve (a n) (a (n+1))).curry x, by
    change r (a (n+1)) (x.1 * (0 * unitInterval.symm 0)) = _ ∧
      r (a (n+1)) (x.1 * (1 * unitInterval.symm 1)) = _
    simp⟩, by apply Continuous.subtype_mk; exact (curve (a n) (a (n+1))).curry.continuous⟩
  adj_base n := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    change r (a (n+1)) ((r (a n) 0).1 * (t * unitInterval.symm t)) = r (a (n+1)) 0
    have hz : (r (a n) 0).1 = 0 := by change (if a n then (0 : I) else 0) = 0; simp
    rw [hz, zero_mul]

lemma incl (a : ℕ → Bool) (ha : ∀ n, a (n+1) = false → a n = false) :
    IsInclusionPrespectrum (E a) := by
  intro n
  let : T2Space (OMA.S_mo_313236.LoopSpace ((E a).space (n+1)) ((E a).base (n+1))) := by
    unfold OMA.S_mo_313236.LoopSpace
    infer_instance
  apply (ContinuousMap.continuous _).isClosedEmbedding
  intro x y h
  let t : I := ⟨1/2, by constructor <;> norm_num⟩
  have e := congrArg (fun z => z.1 t) h
  change r (a (n+1)) (x.1 * (t * unitInterval.symm t)) =
    r (a (n+1)) (y.1 * (t * unitInterval.symm t)) at e
  apply Subtype.ext
  cases hb : a (n+1) with
  | false =>
    exact (x.2.resolve_left (by simp [ha n hb])).trans
      (y.2.resolve_left (by simp [ha n hb])).symm
  | true =>
    rw [hb] at e
    have eq := congrArg (fun z : D true => z.1.1) e
    change x.1.1 * (t.val * (unitInterval.symm t).val) =
      y.1.1 * (t.val * (unitInterval.symm t).val) at eq
    rw [unitInterval.coe_symm_eq] at eq
    apply Subtype.ext
    norm_num [t] at eq
    linarith

lemma rz (b : Bool) : (r b 0).1 = 0 := by cases b <;> rfl

def arrow (a b : ℕ → Bool)
    (ok : ∀ n, b (n+1) = true → b n = true ∧ a (n+1) = true) :
    PrespectrumHom (E a) (E b) where
  level n := ⟨fun x => r (b n) x.1, by
    exact (r (b n)).continuous.comp (continuous_subtype_val (p := fun x : I => a n = true ∨ x = 0))⟩
  map_base n := by
    change r (b n) (r (a n) 0).1 = r (b n) 0
    rw [rz]
  comm_adj n x := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    change r (b (n+1)) ((r (b n) x.1).1 * (t * unitInterval.symm t)) =
      r (b (n+1)) (r (a (n+1)) (x.1 * (t * unitInterval.symm t))).1
    cases hb : b (n+1) with
    | false => rfl
    | true => rw [(ok n hb).1, (ok n hb).2]; rfl

lemma homext {X Y : Prespectrum} {u v : PrespectrumHom X Y}
    (h : ∀ n x, u.level n x = v.level n x) : u = v := by
  have e : u.level = v.level := funext fun n => ContinuousMap.ext (h n)
  cases u
  cases v
  congr

def A (n : ℕ) := decide (n ≠ 0)
def B (_ : ℕ) := false
def Cc (_ : ℕ) := true
def P (n : ℕ) := decide (n = 0)
def f := arrow A B (by simp [B])
def g := arrow A Cc (by simp [Cc, A])
def i := arrow B P (by simp [P])
def j := arrow Cc P (by simp [P])

def s (n : ℕ) : C((E P).space n, (E Cc).space n) :=
  ⟨fun x => r true x.1, (r true).continuous.comp
    (continuous_subtype_val (p := fun x : I => P n = true ∨ x = 0))⟩

lemma sec (n : ℕ) (x : (E P).space n) : j.level n (s n x) = x :=
  rid (b := P n) x

lemma single (x : D false) : x = r false 0 :=
  Subtype.ext (x.2.resolve_left (by decide))

lemma po : IsPushout f g (E P) i j := by
  constructor
  · apply homext
    intro n x
    cases n with
    | zero =>
      have hx : x = (E A).base 0 := single x
      rw [hx, PrespectrumHom.map_base, PrespectrumHom.map_base]
    | succ => rfl
  intro Z u v huv
  let L (n : ℕ) := (v.level n).comp (s n)
  have hl (n : ℕ) (x : (E Cc).space n) : L n (j.level n x) = v.level n x := by
    cases n with
    | zero => rfl
    | succ n =>
      have eq := congrArg (fun w : PrespectrumHom (E A) Z => w.level (n+1) x) huv
      have e : u.level (n+1) ((E B).base (n+1)) = v.level (n+1) x := eq
      change v.level (n+1) ((E Cc).base (n+1)) = _
      rw [v.map_base, ← e, u.map_base]
  have hb (n : ℕ) : L n ((E P).base n) = Z.base n := by
    rw [← j.map_base, hl, v.map_base]
  have hc : ∀ n x, Z.adj n (L n x) = mapLoop (L (n+1)) (hb (n+1)) ((E P).adj n x) := by
    intro n x
    obtain ⟨y, rfl⟩ : ∃ y, j.level n y = x := ⟨s n x, sec n x⟩
    rw [hl, v.comm_adj, j.comm_adj]
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    exact (hl (n+1) (((E Cc).adj n y).1 t)).symm
  let w : PrespectrumHom (E P) Z := ⟨L, hb, hc⟩
  refine ⟨w, ⟨?_, homext hl⟩, ?_⟩
  · apply homext
    intro n x
    have hx : x = (E B).base n := single x
    rw [hx, PrespectrumHom.map_base, PrespectrumHom.map_base]
  · intro k hk
    apply homext
    intro n x
    have e := congrArg (fun z : PrespectrumHom (E Cc) Z => z.level n (s n x)) hk.2
    change k.level n (j.level n (s n x)) = w.level n x at e
    rwa [sec] at e

lemma bad : ¬ IsInclusionPrespectrum (E P) := by
  intro h
  have eq : (E P).adj 0 (r true 0) = (E P).adj 0 (r true 1) := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    rfl
  have e := (h 0).injective eq
  have z : (0 : I) = 1 := congrArg (fun x : D true => x.1) e
  exact zero_ne_one z

end OMA.Aux_mo_313236

open OMA.Aux_mo_313236 in
theorem OMA.solution : type_of% @OMA.S_mo_313236.main := by
  exact ⟨E A, E B, E Cc, E P, f, g, i, j, incl A (by simp [A]),
    incl B (by simp [B]), incl Cc (by simp [Cc]), po, bad⟩
