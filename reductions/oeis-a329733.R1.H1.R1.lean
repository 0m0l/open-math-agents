import OMAReductions.R_oeis_a329733_R1
namespace OMA.CubeRecord

private theorem nine_ordered {a b c d e f g h i : Nat}
    (ab : a < b) (bc : b < c) (cd : c < d) (de : d < e) (ef : e < f) (fg : f < g) (gh : g < h) (hi : h < i) :
    [a,b,c,d,e,f,g,h,i].Nodup ∧ ∀ z∈[a,b,c,d,e,f,g,h,i], a ≤ z ∧ z ≤ i := by
  constructor
  · simp [List.Nodup] <;> omega
  · intro z hz
    simp at hz
    rcases hz with e|e|e|e|e|e|e|e|e <;> omega

private theorem ordered_grid (a b u : Nat) (ap : 0 < a) (up : 0 < u)
    (gap : 2*(a+u) < u*b) :
    ∃ xs : List Nat, xs.Nodup ∧ a*b∈xs ∧ (a+2*u)*(b+2)∈xs ∧
      (∀ z∈xs, a*b ≤ z ∧ z ≤ (a+2*u)*(b+2)) ∧ ∃ w, xs.prod=w^3 := by
  let A:=a+u
  let B:=a+2*u
  let z:=b+1
  let t:=b+2
  have gap₁ : a*t < A*b := by
    dsimp only [A,t]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_two,Nat.two_mul] at gap ⊢; omega
  have gap₂ : A*t < B*b := by
    have bu : B=A+u := by dsimp only [B,A]; omega
    calc A*t = A*b+2*A := by dsimp only [t]; grind +ring
         _ < A*b+u*b := Nat.add_lt_add_left gap _
         _ = B*b := by rw [bu]; exact (Nat.add_mul A u b).symm
  have row (w : Nat) (hw : 0 < w) : w*b < w*z ∧ w*z < w*t :=
    ⟨Nat.mul_lt_mul_of_pos_left (by dsimp only [z]; omega) hw,
     Nat.mul_lt_mul_of_pos_left (by dsimp only [z,t]; omega) hw⟩
  have p := row a ap
  have q := row A (by dsimp only [A]; omega)
  have r := row B (by dsimp only [B]; omega)
  have cert := nine_ordered p.1 p.2 gap₁ q.1 q.2 gap₂ r.1 r.2
  refine ⟨[a*b,a*z,a*t,A*b,A*z,A*t,B*b,B*z,B*t],cert.1,by simp,by simp [B,t],cert.2,
    a*A*B*b*z*t,?_⟩
  simp only [List.prod_cons,List.prod_nil,Nat.mul_one,Nat.pow_succ,Nat.pow_zero]
  ac_rfl

/-- Every composite integer has a cube-product set whose largest element is at most twice its minimum plus eight. -/
theorem composite_grid_all {r s : Nat} (hr : 2 ≤ r) (hrs : r ≤ s) :
    ∃ m  ≤  2*(r*s)+8, ∃ xs : List Nat, xs.Nodup ∧ r*s∈xs ∧ m∈xs ∧
      (∀ z∈xs, r*s ≤ z ∧ z ≤ m) ∧ ∃ w, xs.prod=w^3 := by
  by_cases wide : 2*(r+2) < s
  · have h := ordered_grid r s 1 (by omega) (by decide) (by omega)
    have bound : (r+2)*(s+2)  ≤  2*(r*s)+8 := by
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hr
      obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show 2 ≤ s by omega)
      rw [hj,hk]; simp only [Nat.add_mul,Nat.mul_add,Nat.mul_two,Nat.two_mul] <;> omega
    exact ⟨_,bound,by simpa using h⟩
  by_cases r25 : 25 ≤ r
  · have h := ordered_grid s r 10 (by omega) (by decide) (by omega)
    have bound : (s+20)*(r+2)  ≤  2*(r*s)+8 := by
      have q := Nat.mul_le_mul_right s r25
      rw [Nat.add_mul,Nat.mul_add,Nat.mul_add,Nat.mul_comm s r]; omega
    exact ⟨_,bound,by simpa only [Nat.reduceMul,Nat.mul_comm s r] using h⟩
  let box (a b u v : Nat) : List Nat :=
    [a*b,a*(b+v),a*(b+2*v),(a+u)*b,(a+u)*(b+v),(a+u)*(b+2*v),
     (a+2*u)*b,(a+2*u)*(b+v),(a+2*u)*(b+2*v)]
  let good (a b u v : Nat) : Prop := (a+2*u)*(b+2*v) ≤ 2*(a*b)+8 ∧ (box a b u v).Nodup
  have complete (u v : Nat) (h : good r s u v) :
      ∃ m  ≤  2*(r*s)+8, ∃ xs : List Nat, xs.Nodup ∧ r*s∈xs ∧ m∈xs ∧
        (∀ z∈xs, r*s ≤ z ∧ z ≤ m) ∧ ∃ w, xs.prod=w^3 := by
    refine ⟨_,h.1,_,h.2,by simp [box],by simp [box],?_,
      r*(r+u)*(r+2*u)*s*(s+v)*(s+2*v),?_⟩
    · intro z hz
      simp only [box,List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with e|e|e|e|e|e|e|e|e <;> subst z <;>
        constructor <;> apply Nat.mul_le_mul <;> omega
    · simp only [box,List.prod_cons,List.prod_nil,Nat.mul_one,Nat.pow_succ,Nat.pow_zero]
      ac_rfl
  let misses : List Nat := [4,6,8,9,12,16,18,20,24,25,30,32,36,40,49,64]
  have checked : ∀ a : Fin 25, ∀ b : Fin 53, 2 ≤ a.val → a.val ≤ b.val → b.val ≤ 2*(a.val+2) →
      a.val*b.val∈misses ∨ good a b 1 1 ∨ good a b 1 2 ∨ good a b 1 3 ∨ good a b 2 1 := by
    unfold good box misses
    decide +kernel
  have got := checked ⟨r,by omega⟩ ⟨s,by omega⟩ hr hrs (show s ≤ 2*(r+2) by omega)
  change r*s∈misses ∨ good r s 1 1 ∨ good r s 1 2 ∨ good r s 1 3 ∨ good r s 2 1 at got
  rcases got with small|h|h|h|h
  ·
    simp only [misses,List.mem_cons,List.not_mem_nil,or_false] at small
    rcases small with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h]
    · refine ⟨9,by decide,[4, 6, 8, 9],by decide,by decide,by decide,?_, 12,by decide⟩
      intro z hz; simp at hz; omega
    · refine ⟨18,by decide,[6, 8, 16, 18],by decide,by decide,by decide,?_, 24,by decide⟩
      intro z hz; simp at hz; omega
    · refine ⟨8,by decide,[8],by decide,by decide,by decide,?_, 2,by decide⟩
      intro z hz; simp at hz; omega
    · refine ⟨16,by decide,[9, 12, 16],by decide,by decide,by decide,?_, 12,by decide⟩
      intro z hz; simp at hz; omega
    · refine ⟨18,by decide,[12, 18],by decide,by decide,by decide,?_, 6,by decide⟩
      intro z hz; simp at hz; omega
    · refine ⟨25,by decide,[16, 20, 25],by decide,by decide,by decide,?_, 20,by decide⟩
      intro z hz; simp at hz; omega
    · refine ⟨25,by decide,[18, 20, 24, 25],by decide,by decide,by decide,?_, 60,by decide⟩
      intro z hz; simp at hz; omega
    · refine ⟨36,by decide,[20, 24, 25, 27, 32, 36],by decide,by decide,by decide,?_, 720,by decide⟩
      intro z hz; simp at hz; omega
    · refine ⟨42,by decide,[24, 27, 28, 30, 32, 35, 40, 42],by decide,by decide,by decide,?_, 10080,by decide⟩
      intro z hz; simp at hz; omega
    · refine ⟨36,by decide,[25, 27, 30, 36],by decide,by decide,by decide,?_, 90,by decide⟩
      intro z hz; simp at hz; omega
    · refine ⟨45,by decide,[30, 32, 40, 45],by decide,by decide,by decide,?_, 120,by decide⟩
      intro z hz; simp at hz; omega
    · refine ⟨49,by decide,[32, 35, 40, 45, 48, 49],by decide,by decide,by decide,?_, 1680,by decide⟩
      intro z hz; simp at hz; omega
    · refine ⟨48,by decide,[36, 48],by decide,by decide,by decide,?_, 12,by decide⟩
      intro z hz; simp at hz; omega
    · refine ⟨60,by decide,[40, 45, 49, 54, 56, 60],by decide,by decide,by decide,?_, 2520,by decide⟩
      intro z hz; simp at hz; omega
    · refine ⟨56,by decide,[49, 56],by decide,by decide,by decide,?_, 14,by decide⟩
      intro z hz; simp at hz; omega
    · refine ⟨64,by decide,[64],by decide,by decide,by decide,?_, 4,by decide⟩
      intro z hz; simp at hz; omega
  · exact complete 1 1 h
  · exact complete 1 2 h
  · exact complete 1 3 h
  · exact complete 2 1 h

end OMA.CubeRecord
namespace OMA.CubeRecord
open OMA.S_oeis_a329733

private theorem grid_prod_toFinset (xs : List Nat) (nodup : xs.Nodup) : (∏ z ∈ xs.toFinset, z) = xs.prod := by
  induction xs with
  | nil => simp
  | cons z zs ih =>
    have h := List.nodup_cons.mp nodup
    have fresh : z ∉ zs.toFinset := by simpa using h.1
    simp only [List.toFinset_cons,Finset.prod_insert fresh,List.prod_cons,ih h.2]

/-- A composite integer has a cube-product chain ending by twice the integer plus eight. -/
theorem composite_endpoint_all (n : Nat) (big : 2 ≤ n) (comp : ¬n.Prime) : a732 n  ≤  2*n+8 := by
  obtain ⟨r,rd,rp,rlt⟩ := Nat.exists_dvd_of_not_prime2 (by omega) comp
  obtain ⟨s,rs⟩ := rd
  have sp : 2 ≤ s := by
    by_contra! h
    interval_cases s <;> simp_all
  have pass (i j : Nat) (ip : 2 ≤ i) (ij : i ≤ j) (prod : n=i*j) : a732 n  ≤  2*n+8 := by
    obtain ⟨m,cap,xs,du,hx,hm,inside,w,cube⟩ := composite_grid_all ip ij
    have v : validSet n m xs.toFinset := by
      refine ⟨?_,by simpa using hm,?_,⟨w,?_⟩⟩
      · exact List.mem_toFinset.mpr (by simpa only [prod] using hx)
      · intro z hz
        have t := inside z (List.mem_toFinset.mp hz)
        exact ⟨by simpa only [prod] using t.1,t.2⟩
      · rw [grid_prod_toFinset xs du,cube]
    have ub : a732 n  ≤  m := Nat.sInf_le (show m ∈ {z : Nat | ∃ S : Finset Nat, validSet n z S} from ⟨xs.toFinset,v⟩)
    exact ub.trans (by simpa only [prod] using cap)
  by_cases order : r ≤ s
  · exact pass r s (by omega) order rs
  · exact pass s r sp (by omega) (rs.trans (Nat.mul_comm ..))

theorem composite_endpoint (n : Nat) (big : 10000 ≤ n) (comp : ¬n.Prime) : a732 n  ≤  2*n+8 :=
  composite_endpoint_all n (by omega) comp

/-- Both endpoints are compulsory. A valid set is determined by its intersection
with the open interval, including when the endpoints coincide. -/
theorem count_le_open_endpoint (n : Nat) : a n  ≤  2^(a732 n - n - 1) := by
  classical
  let m := a732 n
  let U := (Finset.Ioo n m).powerset
  let F := U.image (fun T => insert n (insert m T))
  have incl : {S : Finset Nat | validSet n (a732 n) S} ⊆ (F : Set (Finset Nat)) := by
    intro S ok
    have hn : n ∈ S := ok.1
    have hm : m ∈ S := ok.2.1
    apply Finset.mem_image.mpr
    refine ⟨(S.erase n).erase m, Finset.mem_powerset.mpr ?_, ?_⟩
    · intro z hz
      simp only [Finset.mem_erase] at hz
      have h : n ≤ z ∧ z ≤ m := ok.2.2.1 z hz.2.2
      exact Finset.mem_Ioo.mpr ⟨by omega,by omega⟩
    · ext z
      by_cases x : z=n
      · subst z; simp [hn]
      by_cases y : z=m
      · subst z; simp [hm]
      · simp [x,y]
  calc a n  ≤  (F : Set (Finset Nat)).ncard := Set.ncard_le_ncard incl (Finset.finite_toSet F)
       _ = F.card := Set.ncard_coe_finset F
       _  ≤  U.card := Finset.card_image_le
       _ = 2^((Finset.Ioo n m).card) := Finset.card_powerset _
       _ = 2^(a732 n - n - 1) := by congr 1 <;> simp only [Nat.card_Ioo,m] <;> omega

/-- Uniform count bound for every composite, including the finite initial range. -/
theorem composite_count_all (n : Nat) (big : 2 ≤ n) (comp : ¬n.Prime) : a n  ≤  2^(n+7) := by
  have e := composite_endpoint_all n big comp
  apply (count_le_open_endpoint n).trans
  apply Nat.pow_le_pow_right (by decide)
  omega

/-- Upper bound for the number of minimal cube-product chains starting at a large composite. -/
theorem composite_count (n : Nat) (big : 10000 ≤ n) (comp : ¬n.Prime) : a n  ≤  2^(n+9) :=
  (composite_count_all n (by omega) comp).trans (Nat.pow_le_pow_right (by decide) (by omega))

end OMA.CubeRecord

namespace OMA.R_oeis_a329733_R1_H1_R1
open OMA.S_oeis_a329733

/-- The finite comparison, including the two non-record initial positions. -/
def H1 : Prop := ∀ n : Nat, 0 < n → n < 10000 → (¬ n.Prime ∨ n = 2) →
    ∃ k < n, a n  ≤  a k

/-- A quantitative lower bound for the number of optimal cube-product sets at a prime. -/
def H2 : Prop := ∀ p : Nat, p.Prime → 972  ≤  p →
    2^(2*p - 1 - 2*Nat.primeCounting (3*p))  ≤  a p

/-- A prime in a short interval with an explicit bound on the prime-counting function. -/
def H3 : Prop := ∀ n : Nat, 10000  ≤  n → ∃ p < n,
    p.Prime ∧ 972  ≤  p ∧ n+9  ≤  2*p - 1 - 2*Nat.primeCounting (3*p)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a329733_R1.H1 := by
  intro small lower earlier n record
  by_cases zero : n = 0
  · exact Or.inl zero
  by_cases oddPrime : n.Prime ∧ n ≠ 2
  · exact Or.inr oddPrime
  exfalso
  by_cases cut : n < 10000
  · have exceptional : ¬ n.Prime ∨ n = 2 := by
      by_cases hp : n.Prime
      · exact Or.inr (by by_contra hn; exact oddPrime ⟨hp,hn⟩)
      · exact Or.inl hp
    obtain ⟨k,lt,count⟩ := small n (by omega) cut exceptional
    exact (Nat.not_lt_of_ge count) (record k lt)
  · have comp : ¬ n.Prime := fun hp => oddPrime ⟨hp,by omega⟩
    obtain ⟨p,lt,hp,p0,expo⟩ := earlier n (by omega)
    have bounds := (OMA.CubeRecord.composite_count n (by omega) comp).trans
      ((Nat.pow_le_pow_right (by decide : 0 < 2) expo).trans (lower p hp p0))
    exact (Nat.not_lt_of_ge bounds) (record p lt)
end OMA.R_oeis_a329733_R1_H1_R1
