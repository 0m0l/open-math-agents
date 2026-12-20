import OMAStatements.S_mo_360080
import Mathlib

private lemma uniq {T : Type*} [CommRing T] (x b c : T) (h : x*b*x=x) (i : b*x*b=b) (j : x*c*x=x) (k : c*x*c=c) : b=c := by
  have e : x*b=x*c := calc
    x*b = (x*c*x)*b := by rw [j]
    _ = (x*b*x)*c := by ring
    _ = x*c := by rw [h]
  calc
    b = b*(x*b) := by simpa [mul_assoc] using i.symm
    _ = (x*b)*c := by rw [e]; rw [← e]; linear_combination b*e - c*e + (c-b)*e + b*e
    _ = c := by rw [e]; simpa [mul_comm, mul_assoc] using k

theorem OMA.solution : type_of% @OMA.S_mo_360080.main := by
  intro R _ a S Q f
  let g := algebraMap R S
  let p := Ideal.Quotient.mk (Ideal.span {a})
  let d : S := IsLocalization.Away.invSelf a
  let b : S × Q := (d,0)
  have hd : g a * d = 1 := IsLocalization.Away.mul_invSelf a
  have hp : p a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton a))
  have hfa : f a = (g a,0) := Prod.ext rfl hp
  have h1 : f a*b*f a=f a := by rw [hfa]; apply Prod.ext <;> simp [b,hd]
  have h2 : b*f a*b=b := by rw [hfa]; apply Prod.ext <;> simp [b,mul_comm d (g a),hd]
  constructor
  · intro T _ u v H
    have E (r : R) : u (f r)=v (f r) := DFunLike.congr_fun H r
    have B : u b=v b := by
      apply uniq (u (f a))
      · simpa using congrArg u h1
      · simpa using congrArg u h2
      · rw [E]; simpa using congrArg v h1
      · rw [E]; simpa using congrArg v h2
    have L (s : S) : u (s,0)=v (s,0) := by
      obtain ⟨n,r,hr⟩ := IsLocalization.Away.surj a s
      change s * g a ^ n = g r at hr
      have hz : (s,0) = f r * b^n * (f a*b) := by
        apply Prod.ext
        · change s = g r * d^n * (g a*d)
          rw [← hr,hd,mul_one,mul_assoc,← mul_pow,hd,one_pow,mul_one]
        · simp [hfa,b]
      rw [hz]; simp only [map_mul,map_pow,E,B]
    ext ⟨s,q⟩
    obtain ⟨r,hr⟩ := Ideal.Quotient.mk_surjective q
    have hz : (s,q) = (s-g r,0) + f r := by apply Prod.ext <;> simp [f,g,hr]
    rw [hz,map_add,map_add,L,E]
  · intro _ _ _ H
    obtain ⟨r,hr⟩ := H (1,0)
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self r with h|h
    · have hh := (Prod.isUnit_iff.mp (hr ▸ h.map f)).2
      simpa using hh
    · have hh := h.map f
      rw [map_sub,map_one,hr] at hh
      have := (Prod.isUnit_iff.mp hh).1
      simpa using this
