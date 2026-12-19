import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R2
import Mathlib

/-! Recover a unique satisfying assignment bit from a bounded union of rows. -/
-- Credit: @NotoriousPyro
namespace OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R2_H1_R1
open ComplexityTheory

/- A promise problem on plain dense 3-CNF. Only the first bit is requested,
and only for a unique satisfying assignment on the variables actually indexed.
See Calabro, Impagliazzo, Kabanets and Paturi, The Complexity of Unique k-SAT,
for the isolation context. The exponential-time lower bound is open. -/
def H1 : Prop :=
  ¬ ∃ bit : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime bit ∧
    ∀ t : ℕ, 0 < t → ∀ M : List Bool, M.length = (2*t^4)^3 →
      let n := 2*t^4
      let lit := fun (w : ℕ → Bool) (i : Fin n) => w (i.val/2) ^^ decide (i.val%2=1)
      let sat := fun (w : ℕ → Bool) => ∀ i j l : Fin n,
        (M[(i.val*n+j.val)*n+l.val]?).getD false = true →
        lit w i = true ∨ lit w j = true ∨ lit w l = true
      ∀ w, sat w → (∀ v, sat v → ∀ a < t^4, v a = w a) →
        bit ((List.replicate t false,List.replicate (2^(4*t^3+12)) false),M) = w 0

/-- Compile one call to an arbitrary list function. Reindex the old tensor,
add two rows forcing fresh variables to negate variable zero, rebuild the
unary clock and read the marker with default false. -/
def H2 : Prop :=
  ∀ pick : ((List Bool × List Bool) × List Bool) → List Bool, IsPolyTime pick →
    ∃ bit : ((List Bool × List Bool) × List Bool) → Bool, IsPolyTime bit ∧
    ∀ t : ℕ, 0 < t → ∀ M : List Bool, M.length = (2*t^4)^3 →
      let n := 2*t^4
      let m := 2*(2*t)^4
      ∃ N : List Bool, N.length = m^3 ∧
        (∀ i j l : Fin m,
          (N[(i.val*m+j.val)*m+l.val]?).getD false = true ↔
          (i.val < n ∧ j.val < n ∧ l.val < n ∧
            (M[(i.val*n+j.val)*n+l.val]?).getD false = true) ∨
          (i.val = j.val ∧ n ≤ l.val ∧
            ((i.val = 0 ∧ l.val%2 = 0) ∨ (i.val = 1 ∧ l.val%2 = 1)))) ∧
        bit ((List.replicate t false,List.replicate (2^(4*t^3+12)) false),M) =
          ((pick ((List.replicate (2*t) false,
            List.replicate (2^(4*(2*t)^3+12)) false),N))[n+1]?).getD false

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R2.H1 := by
  rintro hard compile ⟨pick,fast,valid⟩
  obtain ⟨bit,time,build⟩ := compile pick fast
  apply hard
  refine ⟨bit,time,?_⟩
  intro t ht M len n lit sat w hw unique
  obtain ⟨N,size,shape,output⟩ := build t ht M len
  let m := 2*(2*t)^4
  have gap : t^4 + (2*t)^2 < (2*t)^4 := by
    have h : t^2 ≤ t^4 := Nat.pow_le_pow_right ht (by decide)
    nlinarith [show 0 < t^2 by positivity]
  have pos : 0 < t^4 := by positivity
  let row := fun i j : Fin m => Finset.univ.filter fun l : Fin m =>
    (N[(i.val*m+j.val)*m+l.val]?).getD false = true
  let val := fun (v : ℕ → Bool) (i : Fin m) => v (i.val/2) ^^ decide (i.val%2=1)
  let solves := fun v => ∀ i j l : Fin m, l ∈ row i j →
      val v i = true ∨ val v j = true ∨ val v l = true
  have satN : ∃ u, solves u := by
    let u := fun a => if a < t^4 then w a else !(w 0)
    refine ⟨u,?_⟩
    intro i j l hl
    rcases (shape i j l).mp (Finset.mem_filter.mp hl).2 with ⟨a,b,c,e⟩|⟨_,fresh,f⟩
    · have eq (x : Fin m) (hx : x.val < 2*t^4) : val u x = lit w ⟨x.val,hx⟩ := by
        simp [val,lit,u,show x.val/2 < t^4 by omega]
      rw [eq i a,eq j b,eq l c]
      exact hw _ _ _ e
    · have big : ¬ l.val/2 < t^4 := by omega
      rcases f with ⟨a,b⟩|⟨a,b⟩ <;> cases h : w 0 <;> simp [val,u,a,b,pos,big,h]
  obtain ⟨D,_,union,v,hv,truth,resid⟩ := valid (2*t) (by omega) N size satN
  have old : sat v := by
    intro i j l hl
    let up := fun x : Fin n => (⟨x.val,by unfold m; have := x.isLt; unfold n at this; omega⟩ : Fin m)
    exact hv (up i) (up j) (up l) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (shape _ _ _).mpr (Or.inl ⟨i.isLt,j.isLt,l.isLt,hl⟩)⟩)
  rw [output,← unique v old 0 pos]
  let z := pick ((List.replicate (2*t) false,List.replicate (2^(4*(2*t)^3+12)) false),N)
  let S := Finset.univ.filter (fun l : Fin m => (z[l.val]?).getD false = true)
  let mark : Fin m := ⟨2*t^4+1,by unfold m; omega⟩
  have flag : mark ∈ S ↔ (z[2*t^4+1]?).getD false = true := by simp [S,mark]
  change (z[2*t^4+1]?).getD false = v 0
  cases h : v 0 with
  | false =>
    let x : Fin m := ⟨0,by unfold m; omega⟩
    let y : Fin m := ⟨2*t^4,by unfold m; omega⟩
    have mem : y ∈ row x x := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (shape _ _ _).mpr (.inr ⟨rfl,le_rfl,.inl ⟨rfl,by simp [y]⟩⟩)⟩
    have yes : val v x = true ∨ val v x = true ∨ val v y = true := hv _ _ _ mem
    have hy : v (t^4) = true := by simpa [val,x,y,h] using yes
    by_contra! bad
    have hm : val v mark = true := truth mark (flag.mpr (by simpa using bad))
    simp [val,mark,show (2*t^4+1)/2 = t^4 by omega,hy] at hm
  | true =>
    apply flag.mp
    by_contra bad
    let x : Fin m := ⟨1,by unfold m; omega⟩
    have hx : val v x = false := by simp [val,x,h]
    have cap : (row x x \ S).card ≤ (2*t)^2 := resid x x hx hx
    let f := fun a : Fin ((2*t)^2+1) =>
      (⟨2*(t^4+a.val)+1,by unfold m; have := a.isLt; omega⟩ : Fin m)
    have inj : Function.Injective f := by
      intro a b e
      apply Fin.ext
      have eq := congrArg Fin.val e
      simp only [f] at eq
      omega
    have cover : Finset.univ.image f ⊆ row x x \ S := by
      intro l hl
      obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hl
      have large : 2*t^4 ≤ (f a).val := by simp only [f]; omega
      have odd : (f a).val % 2 = 1 := by simp [f]
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (shape _ _ _).mpr (.inr ⟨rfl,large,.inr ⟨rfl,odd⟩⟩)⟩,?_⟩
      intro selected
      change S = D.toFinset.biUnion (fun p => row p.1 p.2) at union
      rw [union] at selected bad
      obtain ⟨p,hp,mem⟩ := Finset.mem_biUnion.mp selected
      rcases (shape p.1 p.2 (f a)).mp (Finset.mem_filter.mp mem).2 with copy|⟨same,_,branch⟩
      · exact (not_lt.mpr large) copy.2.2.1
      · rcases branch with even|neg
        · omega
        · exact bad (Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (shape _ _ _).mpr (.inr ⟨same,by simp [mark],.inr ⟨neg.1,by simp [mark]⟩⟩)⟩⟩)
    have bound := (Finset.card_le_card cover).trans cap
    rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin] at bound
    omega

end OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R3_H1_R2_H1_R1
