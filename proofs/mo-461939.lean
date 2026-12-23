import OMAStatements.S_mo_461939
import Mathlib

-- Problem: mo-461939
-- Upstream: https://mathoverflow.net/questions/461939
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_461939
open OMA.S_mo_461939

local instance inst (A : CRing) : CommRing A.carrier :=
  letI : Add A.carrier := ⟨A.add⟩
  letI : Mul A.carrier := ⟨A.mul⟩
  letI : Neg A.carrier := ⟨A.neg⟩
  letI : Zero A.carrier := ⟨A.zero⟩
  letI : One A.carrier := ⟨A.one⟩
  CommRing.ofMinimalAxioms A.add_assoc A.zero_add A.add_left_neg A.mul_assoc
    A.mul_comm A.one_mul A.left_distrib

lemma collapse (A : CRing) (h : KockLawvere A) : Subsingleton A.carrier := by
  classical
  obtain ⟨b, hb, _⟩ := h (fun d => if d.val = A.zero then A.zero else A.one)
  have hz (d : D A) : d.val = 0 := by
    by_contra hn
    have e := hb d
    change (if d.val = 0 then (0 : A.carrier) else 1) =
      (if (0 : A.carrier) = 0 then 0 else 1) + b * d.val at e
    simp only [if_neg hn, if_true, zero_add] at e
    apply hn
    calc
      d.val = 1 * d.val := (one_mul _).symm
      _ = b * d.val * d.val := congrArg (· * d.val) e
      _ = 0 := by rw [mul_assoc, show d.val * d.val = 0 from d.property, mul_zero]
  obtain ⟨c, _, hc⟩ := h (fun _ => 0)
  have eq (a : A.carrier) : a = c := by
    apply hc
    intro d
    change (0 : A.carrier) = 0 + a * d.val
    rw [hz, mul_zero, zero_add]
  exact ⟨fun x y => (eq x).trans (eq y).symm⟩

def dual (A : CRing) : CRing where
  carrier := A.carrier × A.carrier
  zero := (0, 0)
  one := (1, 0)
  add x y := (x.1 + y.1, x.2 + y.2)
  neg x := (-x.1, -x.2)
  mul x y := (x.1 * y.1, x.1 * y.2 + x.2 * y.1)
  add_assoc := by intros; apply Prod.ext <;> dsimp <;> ring
  zero_add := by intros; simp
  add_comm := by intros; simp [add_comm]
  add_left_neg := by intros; simp
  mul_assoc := by intros; apply Prod.ext <;> dsimp <;> ring
  one_mul := by intros; simp
  mul_comm := by intros; apply Prod.ext <;> dsimp <;> ring
  left_distrib := by intros; apply Prod.ext <;> dsimp <;> ring

def incl (A : CRing) : OMA.S_mo_461939.RingHom A (dual A) where
  toFun x := (x, 0)
  map_zero := rfl
  map_one := rfl
  map_add x y := Prod.ext rfl (zero_add _).symm
  map_mul x y := by
    apply Prod.ext
    · rfl
    · change (0 : A.carrier) = x * 0 + 0 * y
      simp

def eps (A : CRing) : D (dual A) :=
  ⟨(0, 1), by
    change ((0 : A.carrier) * 0, (0 : A.carrier) * 1 + 1 * 0) = (0, 0)
    simp⟩

def specialize {A B : CRing} (φ : OMA.S_mo_461939.RingHom A B) (d : D B) :
    OMA.S_mo_461939.RingHom (dual A) B where
  toFun p := φ.toFun p.1 + φ.toFun p.2 * d.val
  map_zero := by
    change φ.toFun A.zero + φ.toFun A.zero * d.val = 0
    rw [φ.map_zero]
    change (0 : B.carrier) + 0 * d.val = 0
    simp
  map_one := by
    change φ.toFun A.one + φ.toFun A.zero * d.val = 1
    rw [φ.map_zero, φ.map_one]
    change (1 : B.carrier) + 0 * d.val = 1
    simp
  map_add := by
    rintro ⟨a,b⟩ ⟨c,e⟩
    change φ.toFun (A.add a c) + φ.toFun (A.add b e) * d.val =
      (φ.toFun a + φ.toFun b * d.val) + (φ.toFun c + φ.toFun e * d.val)
    rw [φ.map_add, φ.map_add]
    change (φ.toFun a + φ.toFun c) + (φ.toFun b + φ.toFun e) * d.val = _
    ring
  map_mul := by
    rintro ⟨a,b⟩ ⟨c,e⟩
    change φ.toFun (A.mul a c) + φ.toFun (A.add (A.mul a e) (A.mul b c)) * d.val =
      (φ.toFun a + φ.toFun b * d.val) * (φ.toFun c + φ.toFun e * d.val)
    rw [φ.map_add, φ.map_mul, φ.map_mul, φ.map_mul]
    change φ.toFun a * φ.toFun c + (φ.toFun a * φ.toFun e + φ.toFun b * φ.toFun c) * d.val = _
    have hd : d.val ^ 2 = 0 := by rw [sq]; exact d.property
    ring_nf
    simp [hd]

lemma hom_ext {A B : CRing} (f g : OMA.S_mo_461939.RingHom A B)
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  congr
  exact funext h

lemma formula (A : CRing) (f : InternalDFun A) (B : CRing)
    (φ : OMA.S_mo_461939.RingHom A B) (d : D B) :
    f.app B φ d = φ.toFun (f.app (dual A) (incl A) (eps A)).1 +
      φ.toFun (f.app (dual A) (incl A) (eps A)).2 * d.val := by
  have h := f.natural (specialize φ d) (incl A) (eps A)
  have he : (specialize φ d).comp (incl A) = φ := by
    apply hom_ext
    intro x
    change φ.toFun x + φ.toFun A.zero * d.val = φ.toFun x
    rw [φ.map_zero]
    change φ.toFun x + 0 * d.val = φ.toFun x
    simp
  have hd : mapD (specialize φ d) (eps A) = d := by
    apply Subtype.ext
    change φ.toFun A.zero + φ.toFun A.one * d.val = d.val
    rw [φ.map_zero, φ.map_one]
    change 0 + 1 * d.val = d.val
    simp
  rw [he, hd] at h
  exact h.symm

lemma internal (A : CRing) (f : InternalDFun A) :
    ∃ b : A.carrier, ∀ (B : CRing) (φ : OMA.S_mo_461939.RingHom A B) (d : D B),
      f.app B φ d = φ.toFun (f.app A (OMA.S_mo_461939.RingHom.id A) (zeroD A)) +
        φ.toFun b * d.val := by
  refine ⟨(f.app (dual A) (incl A) (eps A)).2, ?_⟩
  intro B φ d
  rw [formula A f B φ d, formula A f A]
  simp only [OMA.S_mo_461939.RingHom.id, zeroD, show A.zero = (0 : A.carrier) from rfl,
    mul_zero, add_zero]

lemma coeff (A : CRing) (a b : A.carrier) :
    ((dual A).add ((incl A).toFun a)
      ((dual A).mul ((incl A).toFun b) (eps A).val)).2 = b := by
  change 0 + (b * 1 + 0 * 0) = b
  simp

def integers : CRing where
  carrier := ℤ
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  neg := (-·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_comm := add_comm
  add_left_neg := neg_add_cancel
  mul_assoc := mul_assoc
  one_mul := one_mul
  mul_comm := mul_comm
  left_distrib := mul_add

end OMA.Aux_mo_461939

open OMA.S_mo_461939 OMA.Aux_mo_461939

theorem OMA.solution : type_of% @OMA.S_mo_461939.main := by
  refine ⟨?_, ?_, ?_, ?_, ⟨integers, show (0 : ℤ) ≠ 1 by decide⟩, ?_, ?_⟩
  · intro R h
    let := collapse R h
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun hn => (hn (Subsingleton.elim _ _)).elim⟩
  · intro R h hn
    exact (hn ((collapse R h).elim _ _)).elim
  · intro R h hn
    exact (hn ((collapse R h).elim _ _)).elim
  · intro R h
    let := collapse R h
    refine ⟨fun _ _ => ⟨R.zero, fun _ => Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩,
      ?_, ?_, ?_⟩ <;> unfold HasDeriv <;> intros <;> exact Subsingleton.elim _ _
  · intro A f
    obtain ⟨b, hb⟩ := internal A f
    refine ⟨b, hb, ?_⟩
    intro c hc
    have e := (hc (dual A) (incl A) (eps A)).symm.trans (hb (dual A) (incl A) (eps A))
    exact (coeff A _ c).symm.trans ((congrArg Prod.snd e).trans (coeff A _ b))
  · intro A f x
    let g : InternalDFun A := {
      app := fun B φ d => f.app B φ (B.add (φ.toFun x) d.val)
      natural := by
        intro B C ψ φ d
        rw [f.natural, ψ.map_add]
        rfl }
    obtain ⟨b, hb⟩ := internal A g
    have base (B : CRing) (φ : OMA.S_mo_461939.RingHom A B) :
        φ.toFun (g.app A (OMA.S_mo_461939.RingHom.id A) (zeroD A)) = f.app B φ (φ.toFun x) := by
      change φ.toFun (f.app A _ (A.add x A.zero)) = _
      rw [A.add_comm, A.zero_add, f.natural]
      rfl
    refine ⟨b, ?_, ?_⟩
    · intro B φ d
      have e := hb B φ d
      rw [base] at e
      exact e
    · intro c hc
      have e := hc (dual A) (incl A) (eps A)
      rw [← base] at e
      have eq := e.symm.trans (hb (dual A) (incl A) (eps A))
      exact (coeff A _ c).symm.trans ((congrArg Prod.snd eq).trans (coeff A _ b))
