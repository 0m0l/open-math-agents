import OMAStatements.S_mo_424685
import Mathlib
open OMA.S_mo_424685

theorem OMA.solution : type_of% @OMA.S_mo_424685.main := by
  classical
  intro G L _ _ _ _ _ _ basis P q hq R V W _ _ _ _ _ ρ σ smooth _ a b _ _ h
  ext v
  have ho := (smooth v).preimage hq
  obtain ⟨U, hU, he⟩ := isOpen_induced_iff.mp ho
  have hu : (1 : G) ∈ U := by
    change (1 : P) ∈ Subtype.val ⁻¹' U
    rw [he]; simp
  obtain ⟨K, hK⟩ := basis U hU hu
  have fixv (p : P) (hp : p.val ∈ K) : ρ (q p) v = v := by
    have ht : p ∈ Subtype.val ⁻¹' U := hK hp
    rwa [he] at ht
  let D (x : G) (p : P) := p.val⁻¹ * x ∈ K
  have uniq {x : G} {p t : P} (hp : D x p) (ht : D x t) : ρ (q p) v = ρ (q t) v := by
    have hm := K.mul_mem ht (K.inv_mem hp)
    have hh : (t⁻¹ * p : P).val ∈ K := by simpa [mul_assoc] using hm
    have hz := congrArg (ρ (q t)) (fixv _ hh)
    rw [← Module.End.mul_apply, ← map_mul, ← map_mul] at hz
    simpa using hz
  let f (x : G) := if h : ∃ p, D x p then ρ (q h.choose) v else 0
  have val {x : G} {p : P} (hp : D x p) : f x = ρ (q p) v := by
    have hx : ∃ t, D x t := ⟨p,hp⟩
    simpa only [f, dif_pos hx] using uniq hx.choose_spec hp
  have leftD (a p : P) (x : G) : D (a.val * x) (a * p) ↔ D x p := by simp [D,mul_assoc]
  have rightD (p : P) (x : G) (k : K) : D (x * k.val) p ↔ D x p := by
    change _⁻¹ * (x * k.val) ∈ K ↔ _
    rw [← mul_assoc]; exact K.mul_mem_cancel_right k.property
  have hf : Ind P q ρ f := by
    constructor
    · intro a x
      by_cases hx : ∃ p, D x p
      · obtain ⟨p,hp⟩ := hx
        rw [val ((leftD a p x).2 hp), val hp]; simp
      · have hy : ¬ ∃ t, D (a.val * x) t := by
          rintro ⟨t,ht⟩; apply hx; refine ⟨a⁻¹ * t, (leftD a (a⁻¹ * t) x).1 ?_⟩; simpa using ht
        simp only [f,dif_neg hx,dif_neg hy,map_zero]
    · refine ⟨K, ?_⟩; intro x k
      by_cases hx : ∃ p, D x p
      · obtain ⟨p,hp⟩ := hx; rw [val ((rightD p x k).2 hp), val hp]
      · have hy : ¬ ∃ p, D (x * k.val) p := fun ⟨p,hp⟩ => hx ⟨p,(rightD p x k).1 hp⟩
        simp only [f,dif_neg hx,dif_neg hy]
  have hone : D 1 1 := by simp [D]
  simpa [Function.comp_apply,val hone] using congrFun (h f hf) 1
