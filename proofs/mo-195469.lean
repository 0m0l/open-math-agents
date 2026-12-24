import OMAStatements.S_mo_195469
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic

open OMA.S_mo_195469

namespace OMA.P_mo_195469

def det {K : Type} [Field K] (L M N : AffineLine K) : K :=
  (L.a*M.b-L.b*M.a)*N.c + (M.a*N.b-M.b*N.a)*L.c + (N.a*L.b-N.b*L.a)*M.c

lemma concurrent_iff {K : Type} [Field K] (L M N : AffineLine K)
    (h : IntersectsUniquely L M) : Concurrent L M N ↔ det L M N = 0 := by
  unfold IntersectsUniquely at h
  constructor
  · rintro ⟨⟨x,y⟩, hL,hM,hN⟩
    unfold OnLine at hL hM hN
    simp only at hL hM hN
    unfold det
    linear_combination (M.a*N.b-M.b*N.a)*hL + (N.a*L.b-N.b*L.a)*hM +
      (L.a*M.b-L.b*M.a)*hN
  · intro hz
    refine ⟨⟨(L.b*M.c-L.c*M.b)/(L.a*M.b-L.b*M.a),
      (L.c*M.a-L.a*M.c)/(L.a*M.b-L.b*M.a)⟩, ?_, ?_, ?_⟩
    · unfold OnLine
      dsimp
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_add' _ _ _ h, div_eq_zero_iff]
      left
      ring
    · unfold OnLine
      dsimp
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_add' _ _ _ h, div_eq_zero_iff]
      left
      ring
    · unfold OnLine
      dsimp
      unfold det at hz
      rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_add' _ _ _ h, div_eq_zero_iff]
      left
      linear_combination hz

def Rep {K : Type} [Field K] (N L M : AffineLine K) (x y : K) : Prop :=
  N.a = x*L.a+y*M.a ∧ N.b = x*L.b+y*M.b ∧ N.c = x*L.c+y*M.c

lemma rep {K : Type} [Field K] (L M N : AffineLine K)
    (h : IntersectsUniquely L M) (hL : IntersectsUniquely N L)
    (hM : IntersectsUniquely N M) (hd : det L M N = 0) :
    ∃ x y : K, x ≠ 0 ∧ y ≠ 0 ∧ Rep N L M x y := by
  unfold IntersectsUniquely at h hL hM
  let x := (N.a*M.b-N.b*M.a)/(L.a*M.b-L.b*M.a)
  let y := (L.a*N.b-L.b*N.a)/(L.a*M.b-L.b*M.a)
  refine ⟨x,y,div_ne_zero hM h,div_ne_zero ?_ h,?_⟩
  · intro hz
    apply hL
    linear_combination -hz
  · unfold Rep x y
    unfold det at hd
    constructor
    · simp only [div_mul_eq_mul_div₀, ← add_div, eq_div_iff h]
      ring
    constructor
    · simp only [div_mul_eq_mul_div₀, ← add_div, eq_div_iff h]
      ring
    · simp only [div_mul_eq_mul_div₀, ← add_div, eq_div_iff h]
      linear_combination hd

lemma constraint {K : Type} [Field K] (O A B Ap Bp X : AffineLine K)
    (a b c d x y : K) (rA : Rep Ap A O a b) (rB : Rep Bp B O c d)
    (rX : Rep X A B x y) (hn : det O A B ≠ 0) (hz : det X Ap Bp = 0) :
    x*b*c+y*a*d = 0 := by
  obtain ⟨ha,hb,hc⟩ := rA
  obtain ⟨ia,ib,ic⟩ := rB
  obtain ⟨ja,jb,jc⟩ := rX
  have h : (x*b*c+y*a*d)*det O A B = 0 := by
    calc
      _ = -det X Ap Bp := by
        unfold det
        rw [ha,hb,hc,ia,ib,ic,ja,jb,jc]
        ring
      _ = 0 := by rw [hz, neg_zero]
  exact (mul_eq_zero.mp h).resolve_right hn

lemma product {K : Type} [Field K] (a b c d e f x y z t m n : K)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hf : f ≠ 0)
    (h1 : x*b*c+y*a*d = 0) (h2 : z*b*e+t*a*f = 0) (h3 : m*d*e+n*c*f = 0) :
    x*m*t+y*n*z = 0 := by
  have h1' : x*b*c = -(y*a*d) := eq_neg_of_add_eq_zero_left h1
  have h2' : t*a*f = -(z*b*e) := eq_neg_of_add_eq_zero_right h2
  have h3' : m*d*e = -(n*c*f) := eq_neg_of_add_eq_zero_left h3
  have h : (x*m*t+y*n*z)*(a*b*c*d*e*f) = 0 := by
    calc
      _ = (x*b*c)*(t*a*f)*(m*d*e)+(y*a*d)*(z*b*e)*(n*c*f) := by ring
      _ = 0 := by rw [h1',h2',h3']; ring
  exact (mul_eq_zero.mp h).resolve_right (by simp [ha,hb,hc,hd,he,hf])

set_option maxHeartbeats 0 in
lemma blocksD : wiringBlocks desarguesWiring =
    [[0,1],[3,4],[0,2,4],[0,3,5],[2,5],[1,4,5],[1,2,3],[0,6,7],[0,8],[0,9],[1,7],[1,6],[1,8,9],[2,7],[3,7],[2,6,9],[2,8],[3,9],[3,6,8],[4,7,9],[4,8],[4,6],[5,9],[5,7,8],[5,6]] := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma blocksN : wiringBlocks nonDesarguesWiring =
    [[0,1],[3,4],[0,2,4],[0,3,5],[2,5],[1,4,5],[1,2,3],[0,6,7],[0,8],[0,9],[1,7],[1,6],[1,8],[1,9],[8,9],[2,7],[3,7],[2,6,9],[2,8],[3,9],[3,6,8],[4,7,9],[4,8],[4,6],[5,9],[5,7,8],[5,6]] := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma validD : IsValidWiringDiagram desarguesWiring := by
  constructor
  · decide +kernel
  · simp only [pairMeetingCount, blocksD]
    decide +kernel

set_option maxHeartbeats 0 in
lemma validN : IsValidWiringDiagram nonDesarguesWiring := by
  constructor
  · decide +kernel
  · simp only [pairMeetingCount, blocksN]
    decide +kernel

set_option maxHeartbeats 0 in
lemma realD : RealizesWiring desarguesWiring desarguesLinesQ := by
  have hp : ∀ i j : Fin 10, i ≠ j → IntersectsUniquely (desarguesLinesQ i) (desarguesLinesQ j) := by
    unfold IntersectsUniquely
    decide +kernel
  have ht : ∀ i j k : Fin 10, i ≠ j → i ≠ k → j ≠ k →
      (det (desarguesLinesQ i) (desarguesLinesQ j) (desarguesLinesQ k) = 0 ↔
        AreConcurrentInWiring desarguesWiring i j k) := by
    simp only [AreConcurrentInWiring, blocksD]
    decide +kernel
  exact ⟨hp, fun i j k hij hik hjk => (concurrent_iff _ _ _ (hp i j hij)).trans (ht i j k hij hik hjk)⟩

set_option maxHeartbeats 0 in
lemma nonreal (K : Type) [Field K] :
    ¬ ∃ A : Fin 10 → AffineLine K, RealizesWiring nonDesarguesWiring A := by
  rintro ⟨A,hp,ht⟩
  have yes (i j k : Fin 10) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (hw : AreConcurrentInWiring nonDesarguesWiring i j k) : det (A i) (A j) (A k) = 0 :=
    (concurrent_iff _ _ _ (hp i j hij)).mp ((ht i j k hij hik hjk).mpr hw)
  have no (i j k : Fin 10) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (hw : ¬ AreConcurrentInWiring nonDesarguesWiring i j k) : det (A i) (A j) (A k) ≠ 0 :=
    fun h => hw ((ht i j k hij hik hjk).mp ((concurrent_iff _ _ _ (hp i j hij)).mpr h))
  obtain ⟨a,b,ha,hb,r4⟩ := rep (A 2) (A 0) (A 4) (hp 2 0 (by decide)) (hp 4 2 (by decide)) (hp 4 0 (by decide)) (yes 2 0 4 (by decide) (by decide) (by decide) (by simp only [AreConcurrentInWiring, blocksN] <;> decide +kernel))
  obtain ⟨c,d,hc,hd,r5⟩ := rep (A 3) (A 0) (A 5) (hp 3 0 (by decide)) (hp 5 3 (by decide)) (hp 5 0 (by decide)) (yes 3 0 5 (by decide) (by decide) (by decide) (by simp only [AreConcurrentInWiring, blocksN] <;> decide +kernel))
  obtain ⟨e,f,he,hf,r7⟩ := rep (A 6) (A 0) (A 7) (hp 6 0 (by decide)) (hp 7 6 (by decide)) (hp 7 0 (by decide)) (yes 6 0 7 (by decide) (by decide) (by decide) (by simp only [AreConcurrentInWiring, blocksN] <;> decide +kernel))
  obtain ⟨x,y,hx,hy,r1⟩ := rep (A 2) (A 3) (A 1) (hp 2 3 (by decide)) (hp 1 2 (by decide)) (hp 1 3 (by decide)) (yes 2 3 1 (by decide) (by decide) (by decide) (by simp only [AreConcurrentInWiring, blocksN] <;> decide +kernel))
  obtain ⟨z,t,hz,ht,r9⟩ := rep (A 2) (A 6) (A 9) (hp 2 6 (by decide)) (hp 9 2 (by decide)) (hp 9 6 (by decide)) (yes 2 6 9 (by decide) (by decide) (by decide) (by simp only [AreConcurrentInWiring, blocksN] <;> decide +kernel))
  obtain ⟨m,n,hm,hn,r8⟩ := rep (A 3) (A 6) (A 8) (hp 3 6 (by decide)) (hp 8 3 (by decide)) (hp 8 6 (by decide)) (yes 3 6 8 (by decide) (by decide) (by decide) (by simp only [AreConcurrentInWiring, blocksN] <;> decide +kernel))
  have h1 := constraint (A 0) (A 2) (A 3) (A 4) (A 5) (A 1) a b c d x y r4 r5 r1 (no 0 2 3 (by decide) (by decide) (by decide) (by simp only [AreConcurrentInWiring, blocksN] <;> decide +kernel)) (yes 1 4 5 (by decide) (by decide) (by decide) (by simp only [AreConcurrentInWiring, blocksN] <;> decide +kernel))
  have h9 := constraint (A 0) (A 2) (A 6) (A 4) (A 7) (A 9) a b e f z t r4 r7 r9 (no 0 2 6 (by decide) (by decide) (by decide) (by simp only [AreConcurrentInWiring, blocksN] <;> decide +kernel)) (yes 9 4 7 (by decide) (by decide) (by decide) (by simp only [AreConcurrentInWiring, blocksN] <;> decide +kernel))
  have h8 := constraint (A 0) (A 3) (A 6) (A 5) (A 7) (A 8) c d e f m n r5 r7 r8 (no 0 3 6 (by decide) (by decide) (by decide) (by simp only [AreConcurrentInWiring, blocksN] <;> decide +kernel)) (yes 8 5 7 (by decide) (by decide) (by decide) (by simp only [AreConcurrentInWiring, blocksN] <;> decide +kernel))
  have heq := product a b c d e f x y z t m n ha hb hc hd he hf h1 h9 h8
  apply no 1 8 9 (by decide) (by decide) (by decide) (by simp only [AreConcurrentInWiring, blocksN] <;> decide +kernel)
  obtain ⟨h1a,h1b,h1c⟩ := r1
  obtain ⟨h8a,h8b,h8c⟩ := r8
  obtain ⟨h9a,h9b,h9c⟩ := r9
  calc
    det (A 1) (A 8) (A 9) = (x*m*t+y*n*z)*det (A 2) (A 3) (A 6) := by
      unfold det
      rw [h1a,h1b,h1c,h8a,h8b,h8c,h9a,h9b,h9c]
      ring
    _ = 0 := by rw [heq,zero_mul]

end OMA.P_mo_195469

open OMA.P_mo_195469

theorem OMA.solution : type_of% @OMA.S_mo_195469.main :=
  ⟨⟨validD,realD⟩,⟨validN,nonreal⟩⟩
