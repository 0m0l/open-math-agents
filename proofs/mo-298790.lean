import OMAStatements.S_mo_298790
import Mathlib
open OMA.S_mo_298790
private theorem laws : (∀ x y z, mul (mul x y) z = mul x (mul y z)) ∧ (∀ x, mul oneV x = x ∧ mul x oneV = x) ∧ (∀ x y z, mul (x+y) z = mul x z + mul y z ∧ mul x (y+z) = mul x y + mul x z) := by
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> try constructor
  all_goals ext k; fin_cases k <;> simp [mul, oneV] <;> ring
private theorem zeroMul (x : V) : mul 0 x = 0 ∧ mul x 0 = 0 := by
  constructor <;> ext k <;> fin_cases k <;> simp [mul]
private theorem zeros : (![0,0,0,0] : V) = 0 := by ext k; fin_cases k <;> rfl
theorem OMA.solution : type_of% @OMA.S_mo_298790.main := by
  refine ⟨laws.1,laws.2.1,laws.2.2,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro x y; constructor <;> ext k <;> fin_cases k <;> simp [d,mul,add_comm]
  · intro x; ext k; fin_cases k <;> simp [d]
  · intro i j x y hx hy
    rcases hx with ⟨rfl,h⟩|⟨rfl,h,g,f⟩|rfl <;> rcases hy with ⟨rfl,u⟩|⟨rfl,u,v,w⟩|rfl
    all_goals first | exact Or.inr (Or.inr (zeroMul _).1) | exact Or.inr (Or.inr (zeroMul _).2) | simp [homogeneous,mul, *, zeros]
  · intro i x hx; rcases hx with ⟨rfl,h⟩|⟨rfl,h,g,f⟩|rfl <;> simp [homogeneous,d, *, zeros]
  · intro x y; constructor <;> ext k <;> fin_cases k <;> simp [proj,mul]
  · intro x; ext k; fin_cases k <;> simp [proj,d]
  · intro w; refine ⟨![w 0,w 1,0,0],?_,?_⟩ <;> ext k <;> fin_cases k <;> rfl
  · intro x hx hp
    have a := congrFun hp 0; have b := congrFun hp 1; have c := congrFun hx 3
    change x 0 = 0 at a; change x 1 = 0 at b; change x 2 = 0 at c
    refine ⟨![0,0,x 3,0],?_⟩; ext k; fin_cases k <;> simp [d,a,b,c]
  · refine ⟨![1,0],fun z => mul_comm _ _,?_⟩
    rintro ⟨x,h,hp⟩
    have a := congrFun hp 0; have b := congrFun hp 1
    change x 0 = 1 at a; change x 1 = 0 at b
    have c := congrFun (h.2 ![0,0,1,0]) 2
    simpa [mul,a,b] using c
