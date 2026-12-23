import OMAStatements.S_mo_503294
import Mathlib
/-!
Source: https://mathoverflow.net/questions/503294
Credit: @dzako

Finite cyclic words can test a finite set of candidate marks. For fixed
marks and a given number of colors the test has an explicit finite cutoff.
H1 asks for separated integer rulers meeting these finite tests with
arbitrarily many colors. H2 is the word-closing argument transferring
cyclic tests to arbitrary words on a bounded interval. Scale the rulers
apart to obtain one infinite lacunary witness.
-/
noncomputable section
namespace OMA.R_mo_503294_R1
open Set OMA.S_mo_503294

/-- Finite cyclic coloring tests with one rational separation factor. -/
def H1 : Prop := ∃ k : ℕ, 0 < k ∧ ∀ r : ℕ, 0 < r →
  ∃ B : Finset ℕ, B.Nonempty ∧ (∀ b ∈ B, 0 < b) ∧
    (∀ a ∈ B, ∀ b ∈ B, a < b → (k+1)*a ≤ k*b) ∧
    ∀ (p : ℕ) (hp : 0 < p), p ≤ r^(2*B.sup id) → ∀ c : Fin p → Fin r,
      ∃ x : Fin p, ∃ u ∈ B, ∃ v ∈ B, u < v ∧
          c x = c ⟨(x.val+(v-u))%p,Nat.mod_lt _ hp⟩ ∧
          c x = c ⟨(x.val+2*(v-u))%p,Nat.mod_lt _ hp⟩

/-- Every length-L+1 cyclic word in a suitably short cycle occurs in the
given input with starting position strictly below r^L. -/
def H2 : Prop := ∀ (r L : ℕ) (c : ℕ → Fin r),
  ∃ (p : ℕ) (hp : 0 < p) (_ : p ≤ r^L) (w : Fin p → Fin r),
    ∀ x : Fin p, ∃ a : ℕ, a < r^L ∧ ∀ j ≤ L,
      w ⟨(x.val+j)%p,Nat.mod_lt _ hp⟩ = c (a+j)


theorem combine_blocks {q : ℝ} (hq : 1 < q) (h : ∀ r : ℕ,
    ∃ (B : Finset ℕ) (N : ℕ), B.Nonempty ∧
      ((∀ a ∈ B, 0 < a) ∧ ∀ a ∈ B, ∀ b ∈ B, a < b → q*a ≤ b) ∧
      ∀ c : Fin (N+1) → Fin r, ∃ a : ℕ, ∃ n ∈ diffSet (B : Set ℕ),
      ∃ (ha : 1 ≤ a) (hn : a+2*n ≤ N),
        c ⟨a,by omega⟩ = c ⟨a+n,by omega⟩ ∧ c ⟨a,by omega⟩ = c ⟨a+2*n,by omega⟩) :
    ∃ D : Set ℕ, IsLacunary D ∧ IsRecurrence2 (diffSet D) := by
  classical
  choose B N hne hsep hw using h
  obtain ⟨K : ℕ,hKq⟩ := exists_nat_gt q
  have hK : 0 < K := by exact_mod_cast (show (0:ℝ) < K by linarith)
  let s : ℕ → ℕ := Nat.rec 1 (fun n v => v*((B n).sup id+1)*(K+1))
  have s_succ (n : ℕ) : s (n+1)=s n*((B n).sup id+1)*(K+1) := rfl
  have scale_pos (n : ℕ) : 0 < s n := by
    induction n with
    | zero => exact Nat.zero_lt_one
    | succ n ih => rw [s_succ]; positivity
  have jump : StrictMono s := by
    apply strictMono_nat_of_lt_succ
    intro n
    have hp := scale_pos n
    have hs : s n ≤ s n*((B n).sup id+1) := Nat.le_mul_of_pos_right _ (by omega)
    rw [s_succ]; nlinarith [Nat.zero_le ((B n).sup id)]
  have cross {i j x y : ℕ} (hij : i < j) (hx : x ∈ B i) (hy : 0 < y) : K*(s i*x) < s j*y := by
    have hp := scale_pos i
    have hm : x ≤ (B i).sup id := Finset.le_sup (f:=id) hx
    calc
      K*(s i*x) < s (i+1) := by
        rw [s_succ]; nlinarith [Nat.mul_le_mul_left (K*(s i)) hm]
      _ ≤ s j := jump.monotone hij
      _ ≤ s j*y := Nat.le_mul_of_pos_right _ hy
  let D := {z : ℕ | ∃ i x, x ∈ B i ∧ z = s i * x}
  have pos {z} (hz : z ∈ D) : 0 < z := by
    obtain ⟨i,x,hx,rfl⟩ := hz
    exact Nat.mul_pos (scale_pos i) ((hsep i).1 x hx)
  have infD : D.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    obtain ⟨x,hx⟩ := hne (a+1)
    have hxa := (hsep (a+1)).1 x hx
    refine ⟨s (a+1)*x,⟨a+1,x,hx,rfl⟩,?_⟩
    exact (Nat.lt_succ_self a).trans_le ((jump.id_le _).trans (Nat.le_mul_of_pos_right _ hxa))
  have sp {u v} (hu : u ∈ D) (hv : v ∈ D) (huv : u < v) : q*u ≤ v := by
    obtain ⟨i,x,hx,rfl⟩ := hu
    obtain ⟨j,y,hy,rfl⟩ := hv
    have xpos := (hsep i).1 x hx
    have ypos := (hsep j).1 y hy
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hxy := cross hij hx ypos
      calc
        q*(s i*x:ℕ) ≤ (K:ℝ)*(s i*x:ℕ) := by gcongr
        _ ≤ _ := by exact_mod_cast hxy.le
    · have hxy : x < y := by exact lt_of_mul_lt_mul_left' huv
      have hh := (hsep i).2 x hx y hy hxy
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (s i) (α:=ℝ)) (sub_nonneg.mpr hh)]
    · have hxy := cross hji hy xpos
      have hk : s j * y ≤ K * (s j * y) := Nat.le_mul_of_pos_left _ hK
      change s i * x < s j * y at huv
      exact False.elim ((not_lt_of_ge (le_of_lt huv)) (hk.trans_lt hxy))
  let d := Nat.nth (fun x => x ∈ D)
  have hm : StrictMono d := Nat.nth_strictMono infD
  have md (i : ℕ) : d i ∈ D := Nat.nth_mem_of_infinite infD i
  refine ⟨D,⟨d,hm,pos (md 0),Nat.range_nth_of_infinite infD,q,hq,
    fun i => sp (md _) (md _) (hm (Nat.lt_succ_self i))⟩,?_⟩
  intro r c
  obtain ⟨a,n,⟨v,hv,u,hu,huv,rfl⟩,ha,_,he,hf⟩ := hw r (fun z => c (s r*z.val))
  have hs := scale_pos r
  have hu' : s r * u ∈ D := ⟨r,u,hu,rfl⟩
  have hv' : s r * v ∈ D := ⟨r,v,hv,rfl⟩
  refine ⟨s r*a,s r*(v-u),Nat.mul_pos hs ha,⟨_,hv',_,hu',by gcongr, Nat.mul_sub _ _ _⟩,?_,?_⟩
  · simpa [Nat.mul_add] using he
  · simpa [Nat.mul_add,show s r * (2*(v-u)) = 2*(s r*(v-u)) by ring] using hf


theorem main : H1 → H2 → type_of% @OMA.S_mo_503294.main := by
  classical
  rintro ⟨k,hk,hB⟩ closing
  let q := ((k:ℝ)+1)/k
  have kpos : 0 < (k:ℝ) := by exact_mod_cast hk
  apply combine_blocks (q:=q) (by dsimp [q]; exact (one_lt_div kpos).mpr (by linarith))
  intro r
  let R := r+1
  obtain ⟨B,hne,hpos,hsep,test⟩ := hB R (Nat.succ_pos _)
  let L := 2*B.sup id
  let D := R^L
  let N := D+L+1
  refine ⟨B,N,hne,⟨hpos,?_⟩,?_⟩
  · intro a ha b hb ab
    have hh : ((k:ℝ)+1)*a ≤ k*b := by exact_mod_cast hsep a ha b hb ab
    dsimp [q]; rw [div_mul_eq_mul_div,div_le_iff₀ kpos]; linarith
  · intro col
    let index (n : ℕ) : Fin (N+1) := ⟨min (1+n) N,by omega⟩
    let W (n : ℕ) : Fin R := (col (index n)).castLE (Nat.le_succ r)
    obtain ⟨p,hp,pd,w,hcopy⟩ := closing R L W
    obtain ⟨x,u,hu,v,hv,uv,e1,e2⟩ := test p hp pd w
    obtain ⟨a,ad,h⟩ := hcopy x
    let n := v-u
    have vcap : v ≤ B.sup id := Finset.le_sup (f:=id) hv
    have dn : n ≤ B.sup id := by dsimp [n]; omega
    have e0 := h 0 (Nat.zero_le _)
    have xx : (⟨(x.val+0)%p,Nat.mod_lt _ hp⟩ : Fin p)=x := Fin.ext (by simp [Nat.mod_eq_of_lt x.isLt])
    rw [xx,Nat.add_zero] at e0
    have h1 := h n (by dsimp [L]; omega)
    have h2 := h (2*n) (by dsimp [L]; omega)
    have eh : W a=W (a+n) := e0.symm.trans (e1.trans h1)
    have ef : W a=W (a+2*n) := e0.symm.trans (e2.trans h2)
    have fit : 1+a+2*n ≤ N := by change a<D at ad; dsimp [N,L]; omega
    refine ⟨1+a,n,⟨v,hv,u,hu,uv,rfl⟩,Nat.le_add_right _ _,fit,?_⟩
    apply And.intro <;> apply Fin.ext
    · simpa only [W,index,Fin.val_castLE,Nat.min_eq_left (show 1+a ≤ N by omega),
        Nat.min_eq_left (show 1+(a+n) ≤ N by omega),Nat.add_assoc] using congrArg Fin.val eh
    · simpa only [W,index,Fin.val_castLE,Nat.min_eq_left (show 1+a ≤ N by omega),
        Nat.min_eq_left (show 1+(a+2*n) ≤ N by omega),Nat.add_assoc] using congrArg Fin.val ef
end OMA.R_mo_503294_R1
end
