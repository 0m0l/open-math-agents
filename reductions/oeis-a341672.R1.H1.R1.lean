import OMAReductions.R_oeis_a341672_R1
import Mathlib

-- Credit: @Zihanbubu
-- A341672: a sufficient local repair criterion on individual sides of square rings.
namespace OMA.R_oeis_a341672_R1_H1_R1
open OMA.S_oeis_a341672 Finset Filter
open scoped Topology Classical
noncomputable section

/-- Local repair criterion on each half of a side, starting at transverse
coordinate -1 of ring k+2. A zero charge means that the corresponding
site has been retained. A positive charge pays for a skipped site or a
detour. No path to the origin, asymptotic volume or shortest distance
occurs in this criterion. -/
def H1 : Prop :=
  let point (s : Fin 4) (b : Bool) (k i : ℕ) : ℤ × ℤ :=
    let r := (k:ℤ)+2
    let j := (if b then (i:ℤ) else -(i:ℤ))-1
    if s=0 then (r,j) else if s=1 then (-j,r) else if s=2 then (-r,-j) else (j,-r)
  let len (b : Bool) (k : ℕ) := if b then k+3 else k+1
  ∃ C : ℕ, ∀ (n : ℕ) (s : Fin 4) (b : Bool),
    ∃ (v : ℕ → ℕ → ℤ × ℤ) (d : ℕ → ℕ → ℕ),
      (∀ k ∈ range n, v k 0 = point s b k 0 ∧
        ∀ i < len b k, (d k i = 0 → v k (i+1) = point s b k (i+1)) ∧
          ∃ (l : ℕ) (w : ℕ → ℤ × ℤ), l ≤ 1 + d k i ∧ w 0 = v k i ∧ w l = v k (i+1) ∧
            ∀ j < l, adj (w (j+1)) (w j) ∧ ¬(num (w j)).Prime) ∧
      (∑ k ∈ range n, ((range (len b k)).filter fun i => 0 < d k i).card) ≤
        C * (n + Nat.primeCounting ((2*n+3)^2)) ∧
      (∑ k ∈ range n, ∑ i ∈ range (len b k), (d k i)^2) ≤ C*n^2

/-- The supply of prime labels in the surrounding square is subquadratic.
This is proved unconditionally below. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    ((n:ℝ) + Nat.primeCounting ((2*n+3)^2)) ≤ ε * (n:ℝ)^2

lemma diamond_fin (n : ℕ) :
    {c : ℤ × ℤ | c.1.natAbs + c.2.natAbs < n}.Finite := by
  apply (Set.finite_Icc (-(n:ℤ),-(n:ℤ)) ((n:ℤ),(n:ℤ))).subset
  rintro ⟨x,y⟩ h
  change x.natAbs+y.natAbs < n at h
  rw [Set.mem_Icc]
  change ((-(n:ℤ) ≤ x ∧ -(n:ℤ) ≤ y) ∧ x ≤ n ∧ y ≤ n)
  omega

lemma shell (n : ℕ) (hn : 0 < n) :
    {c : ℤ × ℤ | c.1.natAbs+c.2.natAbs = n}.ncard = 4*n := by
  let S := (univ : Finset (Bool × Bool)) ×ˢ range n
  let p : (Bool × Bool) × ℕ → ℤ × ℤ := fun ⟨⟨a,b⟩,j⟩ =>
    if a then (if b then (j,(n:ℤ)-j) else ((n:ℤ)-j,-(j:ℤ)))
    else (if b then (-(j:ℤ),(j:ℤ)-n) else ((j:ℤ)-n,j))
  have inj : Set.InjOn p (↑S) := by
    rintro ⟨⟨a,b⟩,i⟩ hi ⟨⟨c,d⟩,j⟩ hj e
    have u : i < n := mem_range.mp (mem_product.mp hi).2
    have v : j < n := mem_range.mp (mem_product.mp hj).2
    cases a <;> cases b <;> cases c <;> cases d <;> simp [p] at e ⊢ <;> omega
  have eq : {c : ℤ × ℤ | c.1.natAbs+c.2.natAbs = n} = (↑(S.image p) : Set (ℤ × ℤ)) := by
    ext ⟨x,y⟩
    simp only [Set.mem_ofPred_eq,mem_coe,mem_image]
    constructor
    · intro h
      by_cases a : 0 ≤ x ∧ 0 < y
      · exact ⟨((true,true),x.natAbs),by simp [S];omega,by simp only [p, ↓reduceIte, Prod.mk.injEq];omega⟩
      by_cases b : 0 < x ∧ y ≤ 0
      · exact ⟨((true,false),y.natAbs),by simp [S];omega,by simp only [p, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq];omega⟩
      by_cases c : x ≤ 0 ∧ y < 0
      · exact ⟨((false,true),x.natAbs),by simp [S];omega,by simp only [p, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq];omega⟩
      exact ⟨((false,false),y.natAbs),by simp [S];omega,by simp only [p, ↓reduceIte, Bool.false_eq_true, Prod.mk.injEq];omega⟩
    · rintro ⟨⟨⟨a,b⟩,j⟩,hj,e⟩
      have u : j < n := mem_range.mp (mem_product.mp hj).2
      cases a <;> cases b <;> simp [p] at e <;> omega
  rw [eq,Set.ncard_coe_finset,card_image_of_injOn inj]
  simp [S]

lemma diamond (n : ℕ) (hn : 1 ≤ n) :
    {c : ℤ × ℤ | c.1.natAbs+c.2.natAbs < n}.ncard + 2*n = 2*n^2+1 := by
  induction n, hn using Nat.le_induction with
  | base =>
    have e : {c : ℤ × ℤ | c.1.natAbs+c.2.natAbs < 1} = {(0,0)} := by
      ext ⟨x,y⟩;simp
    rw [e,Set.ncard_singleton]; decide
  | succ n hn ih =>
    let a := fun c : ℤ × ℤ => c.1.natAbs+c.2.natAbs
    have e : {c | a c < n+1} = {c | a c < n} ∪ {c | a c = n} := by
      ext;simp only [Set.mem_union,Set.mem_ofPred_eq];omega
    have d : Disjoint {c | a c < n} {c | a c = n} :=
      Set.disjoint_left.mpr fun _ h k => (ne_of_lt h) k
    have b : {c | a c = n}.Finite :=
      (diamond_fin (n+1)).subset fun c h => Nat.lt_succ_of_le (le_of_eq h)
    change {c | a c < n+1}.ncard + _ = _
    rw [e,Set.ncard_union_eq d (diamond_fin n) b,shell n hn]
    change {c | a c < n}.ncard + 2*n = _ at ih
    nlinarith

-- Short certificates for the four inner ends of the composite lines.
set_option maxHeartbeats 900000 in
lemma start0 : R 3 (2,-1) := by
  refine ⟨(1,-1),by unfold adj;decide,by change ¬Nat.Prime 9;norm_num,?_⟩
  refine ⟨(0,-1),by unfold adj;decide,by change ¬Nat.Prime 8;norm_num,?_⟩
  refine ⟨(0,0),by unfold adj;decide,by change ¬Nat.Prime 1;norm_num,?_⟩
  rfl

set_option maxHeartbeats 900000 in
lemma start1 : R 3 (1,2) := by
  refine ⟨(0,2),by unfold adj;decide,by change ¬Nat.Prime 15;norm_num,?_⟩
  refine ⟨(0,1),by unfold adj;decide,by change ¬Nat.Prime 4;norm_num,?_⟩
  refine ⟨(0,0),by unfold adj;decide,by change ¬Nat.Prime 1;norm_num,?_⟩
  rfl

set_option maxHeartbeats 900000 in
lemma start2 : R 19 (-2,1) := by
  refine ⟨(-3,1),by unfold adj;decide,by change ¬Nat.Prime 39;norm_num,?_⟩
  refine ⟨(-4,1),by unfold adj;decide,by change ¬Nat.Prime 68;norm_num,?_⟩
  refine ⟨(-5,1),by unfold adj;decide,by change ¬Nat.Prime 105;norm_num,?_⟩
  refine ⟨(-6,1),by unfold adj;decide,by change ¬Nat.Prime 150;norm_num,?_⟩
  refine ⟨(-7,1),by unfold adj;decide,by change ¬Nat.Prime 203;norm_num,?_⟩
  refine ⟨(-7,2),by unfold adj;decide,by change ¬Nat.Prime 202;norm_num,?_⟩
  refine ⟨(-7,3),by unfold adj;decide,by change ¬Nat.Prime 201;norm_num,?_⟩
  refine ⟨(-7,4),by unfold adj;decide,by change ¬Nat.Prime 200;norm_num,?_⟩
  refine ⟨(-6,4),by unfold adj;decide,by change ¬Nat.Prime 147;norm_num,?_⟩
  refine ⟨(-5,4),by unfold adj;decide,by change ¬Nat.Prime 102;norm_num,?_⟩
  refine ⟨(-4,4),by unfold adj;decide,by change ¬Nat.Prime 65;norm_num,?_⟩
  refine ⟨(-3,4),by unfold adj;decide,by change ¬Nat.Prime 64;norm_num,?_⟩
  refine ⟨(-2,4),by unfold adj;decide,by change ¬Nat.Prime 63;norm_num,?_⟩
  refine ⟨(-2,3),by unfold adj;decide,by change ¬Nat.Prime 36;norm_num,?_⟩
  refine ⟨(-1,3),by unfold adj;decide,by change ¬Nat.Prime 35;norm_num,?_⟩
  refine ⟨(-1,2),by unfold adj;decide,by change ¬Nat.Prime 16;norm_num,?_⟩
  refine ⟨(0,2),by unfold adj;decide,by change ¬Nat.Prime 15;norm_num,?_⟩
  refine ⟨(0,1),by unfold adj;decide,by change ¬Nat.Prime 4;norm_num,?_⟩
  refine ⟨(0,0),by unfold adj;decide,by change ¬Nat.Prime 1;norm_num,?_⟩
  rfl

set_option maxHeartbeats 900000 in
lemma start3 : R 15 (-1,-2) := by
  refine ⟨(-1,-3),by unfold adj;decide,by change ¬Nat.Prime 45;norm_num,?_⟩
  refine ⟨(-1,-4),by unfold adj;decide,by change ¬Nat.Prime 76;norm_num,?_⟩
  refine ⟨(-1,-5),by unfold adj;decide,by change ¬Nat.Prime 115;norm_num,?_⟩
  refine ⟨(0,-5),by unfold adj;decide,by change ¬Nat.Prime 116;norm_num,?_⟩
  refine ⟨(1,-5),by unfold adj;decide,by change ¬Nat.Prime 117;norm_num,?_⟩
  refine ⟨(2,-5),by unfold adj;decide,by change ¬Nat.Prime 118;norm_num,?_⟩
  refine ⟨(3,-5),by unfold adj;decide,by change ¬Nat.Prime 119;norm_num,?_⟩
  refine ⟨(3,-4),by unfold adj;decide,by change ¬Nat.Prime 80;norm_num,?_⟩
  refine ⟨(3,-3),by unfold adj;decide,by change ¬Nat.Prime 49;norm_num,?_⟩
  refine ⟨(3,-2),by unfold adj;decide,by change ¬Nat.Prime 26;norm_num,?_⟩
  refine ⟨(3,-1),by unfold adj;decide,by change ¬Nat.Prime 27;norm_num,?_⟩
  refine ⟨(2,-1),by unfold adj;decide,by change ¬Nat.Prime 10;norm_num,?_⟩
  refine ⟨(1,-1),by unfold adj;decide,by change ¬Nat.Prime 9;norm_num,?_⟩
  refine ⟨(0,-1),by unfold adj;decide,by change ¬Nat.Prime 8;norm_num,?_⟩
  refine ⟨(0,0),by unfold adj;decide,by change ¬Nat.Prime 1;norm_num,?_⟩
  rfl

lemma anchor (s : Fin 4) (b : Bool) :
  let point (s : Fin 4) (b : Bool) (k i : ℕ) : ℤ × ℤ :=
    let r := (k:ℤ)+2
    let j := (if b then (i:ℤ) else -(i:ℤ))-1
    if s=0 then (r,j) else if s=1 then (-j,r) else if s=2 then (-r,-j) else (j,-r)
  ∀ k, ∃ n ≤ k+19, R n (point s b k 0) := by
  intro point k
  induction k with
  | zero =>
    fin_cases s
    · exact ⟨3,by decide,by simpa [point] using start0⟩
    · exact ⟨3,by decide,by simpa [point] using start1⟩
    · exact ⟨19,by decide,by simpa [point] using start2⟩
    · exact ⟨15,by decide,by simpa [point] using start3⟩
  | succ k ih =>
    obtain ⟨n,l,h⟩ := ih
    refine ⟨n+1,by omega,point s b k 0,?_,?_,h⟩
    · fin_cases s <;> simp [adj,point]
    have e : num (point s b k 0) = (k+2)*(4*k+5+2*s.val) := by
      have p : |(k:ℤ)+2| = (k:ℤ)+2 := abs_of_nonneg (by omega)
      have q : (1:ℤ) ≤ (k:ℤ)+2 := by omega
      have pb : |(-2:ℤ)+ -(k:ℤ)| = (k:ℤ)+2 := by rw [abs_of_nonpos (by omega)];omega
      fin_cases s <;>
        simp [point,num,p,pb,max_eq_left q,max_eq_right q] <;>
        split_ifs <;> try omega
      all_goals
        apply Int.natCast_inj.mp
        rw [Int.toNat_of_nonneg (by nlinarith)]
        push_cast
        ring
    rw [e]
    intro a
    have d : k+2 ∣ (k+2)*(4*k+5+2*s.val) := dvd_mul_right _ _
    rcases (Nat.dvd_prime a).mp d with e|e
    · omega
    · nlinarith

theorem H2_holds : H2 := by
  intro ε he
  let N (n : ℕ) := (2*n+3)^2
  have t : Tendsto (fun n => (N n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono
      (fun n : ℕ => show id n ≤ N n by unfold N id; nlinarith) tendsto_id)
  have h := t.eventually (Chebyshev.eventually_primeCounting_le (show (0:ℝ)<1 by norm_num))
  filter_upwards [h,(Real.tendsto_log_atTop.comp t).eventually
    (eventually_ge_atTop ((Real.log 4+1)*50/ε)),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (2/ε)),
    eventually_ge_atTop 1] with n hn hl hv hu
  rw [Nat.floor_natCast] at hn
  change (Real.log 4+1)*50/ε ≤ Real.log (N n) at hl
  change 2/ε ≤ (n:ℝ) at hv
  rw [div_le_iff₀ he] at hl hv
  have pos : 0 < Real.log 4 + 1 := by positivity
  have u : (1:ℝ) ≤ n := by exact_mod_cast hu
  have a : (N n:ℝ) ≤ 25*(n:ℝ)^2 := by
    unfold N
    push_cast
    nlinarith
  have b : 0 < Real.log (N n) := by
    by_contra! z
    nlinarith
  have g : (Nat.primeCounting (N n):ℝ) ≤ ε*(n:ℝ)^2/2 := by
    apply hn.trans
    rw [div_le_iff₀ b]
    linarith only [mul_le_mul_of_nonneg_right hl (sq_nonneg (n:ℝ)),
      mul_le_mul_of_nonneg_left a pos.le]
  change (n:ℝ) + Nat.primeCounting (N n) ≤ _
  nlinarith only [g,mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

lemma step_back {l j : ℕ} {w : ℕ → ℤ × ℤ}
    (h : ∀ i < l, adj (w (i+1)) (w i) ∧ ¬ (num (w i)).Prime)
    (a : R j (w 0)) : R (j+l) (w l) := by
  induction l with
  | zero => exact a
  | succ l ih =>
    obtain ⟨m,p⟩ := h l (by omega)
    exact ⟨w l,m,p,ih (fun i hi => h i (by omega))⟩

lemma radius' {j : ℕ} {c : ℤ × ℤ} (h : R j c) :
    c.1.natAbs + c.2.natAbs ≤ j := by
  induction j generalizing c with
  | zero => simp [R] at h; simp [h]
  | succ j ih =>
    obtain ⟨d,e,_,u⟩ := h
    have := ih u
    unfold adj at e
    omega

/-- A prefix bound along one oriented half-side. Gaps occur only at the
charged indices or in a short terminal interval near the diamond boundary. -/
lemma ray {n k m : ℕ} {B : Set (ℤ × ℤ)} (p v : ℕ → ℤ × ℤ) (d : ℕ → ℕ)
    (hB : ∀ c ∈ B, c.1.natAbs+c.2.natAbs < n ∧ ¬ ∃ j < n, R j c)
    (initial : ∃ j ≤ k+19, R j (v 0))
    (dist : ∀ i, k+i ≤ (p i).1.natAbs + (p i).2.natAbs)
    (links : ∀ i < m, (d i = 0 → v (i+1) = p (i+1)) ∧
          ∃ (l : ℕ) (w : ℕ → ℤ × ℤ), l ≤ 1 + d i ∧ w 0 = v i ∧ w l = v (i+1) ∧
            ∀ j < l, adj (w (j+1)) (w j) ∧ ¬(num (w j)).Prime) :
    ((range (m+1)).filter fun i => p i ∈ B).card ≤ 21 + 2*(∑ i ∈ range m, d i) := by
  have reach (i : ℕ) (hi : i ≤ m) : ∃ j ≤ k+19+i+∑ t ∈ range i, d t, R j (v i) := by
    induction i with
    | zero => simpa using initial
    | succ i ih =>
      obtain ⟨j,hj,a⟩ := ih (by omega)
      obtain ⟨l,w,hl,hs,ht,hw⟩ := (links i hi).2
      refine ⟨j+l,by rw [sum_range_succ]; omega,?_⟩
      rw [← ht]
      apply step_back hw
      rwa [hs]
  let D := ∑ i ∈ range m, d i
  let S := (range n).filter fun i => k+i < n ∧ n ≤ k+19+i+D
  let E := (range m).filter fun t => 0 < d t
  have hs : S.card ≤ 19+D := by
    rw [← card_range (19+D)]
    apply card_le_card_of_injOn (fun i => n-1-k-i)
    · intro i hi
      simp [S] at hi
      simp only [mem_coe,mem_range]
      omega
    · intro i hi j hj he
      simp [S] at hi hj
      dsimp at he
      omega
  have he : E.card ≤ D := by
    calc
      E.card = ∑ t ∈ range m, if 0 < d t then 1 else 0 := by simp [E]
      _ ≤ D := sum_le_sum fun t _ => by split <;> omega
  have sub : ((range (m+1)).filter fun i => p i ∈ B) ⊆ S ∪ insert 0 (E.image Nat.succ) := by
    intro i hi
    obtain ⟨hm,h⟩ := mem_filter.mp hi
    rw [mem_range] at hm
    have ⟨a,f⟩ := hB (p i) h
    have := dist i
    by_cases z : n ≤ k+19+i+D
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,z⟩)
    refine mem_union_right _ ?_
    cases i with
    | zero => simp
    | succ t =>
      have ht : t < m := by omega
      by_cases w : 0 < d t
      · exact mem_insert_of_mem (mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_range.mpr ht,w⟩,rfl⟩)
      obtain ⟨j,hj,r⟩ := reach (t+1) ht
      have le : ∑ u ∈ range (t+1), d u ≤ D :=
        sum_le_sum_of_subset (range_mono ht)
      rw [(links t ht).1 (by omega)] at r
      exact (f ⟨j,by omega,r⟩).elim
  have h := (card_le_card sub).trans (card_union_le _ _)
  have u := card_insert_le 0 (E.image Nat.succ)
  have g : (E.image Nat.succ).card ≤ E.card := card_image_le
  change _ ≤ 21 + 2*D
  omega

/-- Truncate charges at M. Sparsity controls the small charges and the
second moment controls the large charges, without any uniform detour bound. -/
lemma sparse (h : H1) :
  let point (s : Fin 4) (b : Bool) (k i : ℕ) : ℤ × ℤ :=
    let r := (k:ℤ)+2
    let j := (if b then (i:ℤ) else -(i:ℤ))-1
    if s=0 then (r,j) else if s=1 then (-j,r) else if s=2 then (-r,-j) else (j,-r)
  let len (b : Bool) (k : ℕ) := if b then k+3 else k+1
  ∃ C : ℕ, ∀ (n M : ℕ) (s : Fin 4) (b : Bool) (B : Set (ℤ × ℤ))
    (_hB : ∀ c ∈ B, c.1.natAbs+c.2.natAbs < n ∧ ¬ ∃ j < n, R j c),
    M * (∑ k ∈ range n, ((range (len b k+1)).filter fun i => point s b k i ∈ B).card)
    ≤ M*21*n + 2*(C*n^2+M^2*(C*(n+Nat.primeCounting ((2*n+3)^2)))) := by
  intro point len
  obtain ⟨C,h⟩ := h
  refine ⟨C,?_⟩
  intro n M s b B hB
  obtain ⟨v,d,hv,supp,energy⟩ := h n s b
  let D (k : ℕ) := ∑ i ∈ range (len b k), d k i
  let E (k : ℕ) := ∑ i ∈ range (len b k), (d k i)^2
  let F (k : ℕ) := ((range (len b k)).filter fun i => 0 < d k i).card
  have md (k : ℕ) : M * D k ≤ E k + M^2*F k := by
    have eq : M^2*F k = ∑ i ∈ range (len b k), if 0 < d k i then M^2 else 0 := by
      simp [← sum_filter,F,mul_comm]
    rw [eq]
    unfold D E
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    split
    · rcases le_total M (d k i) with u | u
      · exact le_trans (Nat.mul_le_mul_right _ u) (by rw [sq];omega)
      · exact le_trans (Nat.mul_le_mul_left _ u) (by simp only [sq];omega)
    · have : d k i = 0 := by omega
      simp [this]
  have tot : M * (∑ k ∈ range n, D k) ≤ C*n^2+M^2*(C*(n+Nat.primeCounting ((2*n+3)^2))) := by
    rw [mul_sum]
    apply (sum_le_sum (fun k _ => md k)).trans
    rw [sum_add_distrib,← mul_sum]
    exact Nat.add_le_add energy (Nat.mul_le_mul_left _ supp)
  have u (k : ℕ) (hk : k ∈ range n) :
      ((range (len b k+1)).filter fun i => point s b k i ∈ B).card ≤ 21+2*D k := by
    have a : ∃ j ≤ k+19, R j (v k 0) := by
      rw [(hv k hk).1]
      exact anchor s b k
    apply ray (point s b k) (v k) (d k) hB a _ (hv k hk).2
    intro i
    fin_cases s <;> cases b <;> simp [point] <;> omega
  apply (Nat.mul_le_mul_left M (sum_le_sum u)).trans
  rw [sum_add_distrib,← mul_sum,sum_const,card_range,smul_eq_mul]
  linarith only [tot]

lemma coords (x y : ℤ) (n : ℕ) (hx : x.natAbs+y.natAbs < n)
    (hr : 3 ≤ x.natAbs+y.natAbs) :
  let point (s : Fin 4) (b : Bool) (k i : ℕ) : ℤ × ℤ :=
    let r := (k:ℤ)+2
    let j := (if b then (i:ℤ) else -(i:ℤ))-1
    if s=0 then (r,j) else if s=1 then (-j,r) else if s=2 then (-r,-j) else (j,-r)
  let len (b : Bool) (k : ℕ) := if b then k+3 else k+1
  ∃ (t : Fin 4 × Bool) (k i : ℕ), k < n ∧ i < len t.2 k + 1 ∧
    point t.1 t.2 k i = (x,y) := by
  intro point len
  let k := max x.natAbs y.natAbs - 2
  let r := (k:ℤ)+2
  have h : ∃ (s : Fin 4) (j : ℤ), -r ≤ j ∧ j ≤ r ∧
      (if s=0 then (r,j) else if s=1 then (-j,r) else if s=2 then (-r,-j) else (j,-r)) = (x,y) := by
    by_cases a : y.natAbs ≤ x.natAbs
    · by_cases b : 0 ≤ x
      · exact ⟨0,y,by unfold r k;omega,by unfold r k;omega,by simp [r,k];omega⟩
      · exact ⟨2,-y,by unfold r k;omega,by unfold r k;omega,by simp [r,k];omega⟩
    · by_cases b : 0 ≤ y
      · exact ⟨1,-x,by unfold r k;omega,by unfold r k;omega,by simp [r,k];omega⟩
      · exact ⟨3,x,by unfold r k;omega,by unfold r k;omega,by simp [r,k];omega⟩
  obtain ⟨s,j,ha,hb,q⟩ := h
  unfold r at ha hb
  by_cases hj : -1 ≤ j
  · refine ⟨(s,true),k,(j+1).toNat,by unfold k;omega,by simp [len];omega,?_⟩
    simp only [point,↓reduceIte,show ((j+1).toNat:ℤ)-1 = j by omega]
    exact q
  · refine ⟨(s,false),k,(-j-1).toNat,by unfold k;omega,by simp [len];omega,?_⟩
    simp only [point,Bool.false_eq_true,↓reduceIte,show -((-j-1).toNat:ℤ)-1 = j by omega]
    exact q

lemma missing (h : H1) :
    ∃ C : ℕ, ∀ (n M : ℕ) (B : Set (ℤ × ℤ))
    (_hB : ∀ c ∈ B, c.1.natAbs+c.2.natAbs < n ∧ ¬ ∃ j < n, R j c),
    M*B.ncard ≤ 13*M + 8*(M*21*n + 2*(C*n^2+M^2*(C*(n+Nat.primeCounting ((2*n+3)^2))))) := by
  let point (s : Fin 4) (b : Bool) (k i : ℕ) : ℤ × ℤ :=
    let r := (k:ℤ)+2
    let j := (if b then (i:ℤ) else -(i:ℤ))-1
    if s=0 then (r,j) else if s=1 then (-j,r) else if s=2 then (-r,-j) else (j,-r)
  let len (b : Bool) (k : ℕ) := if b then k+3 else k+1
  obtain ⟨C,H⟩ := sparse h
  refine ⟨C,?_⟩
  intro n M B hB
  let U := (univ : Finset (Fin 4 × Bool))
  let A (t : Fin 4 × Bool) (k : ℕ) :=
    (range (len t.2 k+1)).filter fun i => point t.1 t.2 k i ∈ B
  let G (t : Fin 4 × Bool) (k : ℕ) := (A t k).image (point t.1 t.2 k)
  let small := (diamond_fin 3).toFinset
  let W := U.biUnion fun t => (range n).biUnion (G t)
  have sub : B ⊆ ↑(small ∪ W) := by
    rintro ⟨x,y⟩ hb
    rw [Finset.mem_coe,Finset.mem_union]
    by_cases z : x.natAbs+y.natAbs < 3
    · left;simpa [small] using z
    obtain ⟨t,k,i,hk,hi,e⟩ := coords x y n (hB _ hb).1 (by omega)
    refine Or.inr (mem_biUnion.mpr ⟨t,mem_univ _,mem_biUnion.mpr
      ⟨k,mem_range.mpr hk,mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,?_⟩,e⟩⟩⟩)
    change point t.1 t.2 k i = (x,y) at e
    rwa [e]
  have z : small.card = 13 := by
    have a := diamond 3 (by decide)
    rw [Set.ncard_eq_toFinset_card _ (diamond_fin 3)] at a
    unfold small
    omega
  have w : B.ncard ≤ 13+W.card := by
    have e := Set.ncard_le_ncard sub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at e
    exact e.trans (by simpa [z] using card_union_le small W)
  have q (t : Fin 4 × Bool) : M*((range n).biUnion (G t)).card ≤
      M*21*n + 2*(C*n^2+M^2*(C*(n+Nat.primeCounting ((2*n+3)^2)))) := by
    apply le_trans _ (H n M t.1 t.2 B hB)
    apply Nat.mul_le_mul_left
    apply le_trans (card_biUnion_le)
    exact sum_le_sum fun k _ => card_image_le
  apply (Nat.mul_le_mul_left M w).trans
  rw [mul_add, mul_comm M 13]
  apply Nat.add_le_add_left
  apply (Nat.mul_le_mul_left M (show W.card ≤ ∑ t ∈ U, ((range n).biUnion (G t)).card from
    card_biUnion_le)).trans
  rw [mul_sum]
  apply (sum_le_sum (fun t _ => q t)).trans
  simp [U]

lemma absorb (n M C P b : ℝ) (hn : 1 ≤ n) (hM : 0 < M) (_hC : 0 ≤ C)
    (hp : 0 ≤ P) (ε : ℝ) (large : 32*C ≤ ε*M)
    (few : (200*M + 16*M^2*C)*(n+P) ≤ (ε*M/2)*n^2)
    (bound : M*b ≤ 13*M + 8*(M*21*n + 2*(C*n^2+M^2*(C*(n+P))))) :
    b + 2*n ≤ ε*n^2 := by
  apply le_of_mul_le_mul_left _ hM
  linarith only [bound,few,mul_le_mul_of_nonneg_right large (sq_nonneg n),
    mul_le_mul_of_nonneg_left hn hM.le,mul_nonneg hM.le hp,hM]

theorem main : H1 → H2 → OMA.R_oeis_a341672_R1.H1 := by
  intro h density ε he
  obtain ⟨C,H⟩ := missing h
  obtain ⟨M,hm⟩ := exists_nat_gt (32*(C:ℝ)/ε)
  rw [div_lt_iff₀ he,mul_comm (M:ℝ)] at hm
  have hM : 0 < (M:ℝ) := pos_of_mul_pos_right
    (lt_of_le_of_lt (by positivity : (0:ℝ) ≤ 32*(C:ℝ)) hm) he.le
  let A := 200*(M:ℝ) + 16*(M:ℝ)^2*C
  have ha : 0 < A := by unfold A;positivity
  filter_upwards [density (ε*M/2/A) (by positivity),eventually_ge_atTop 1] with n few hn
  let D := {c : ℤ × ℤ | c.1.natAbs+c.2.natAbs < n}
  let V := {c : ℤ × ℤ | ∃ j < n, R j c}
  let B := D \ V
  have incl : V ⊆ D := by
    rintro c ⟨j,hj,hc⟩
    exact lt_of_le_of_lt (radius' hc) hj
  have hB := H n M B (fun _ hc => hc)
  have total : (B.ncard:ℝ) + V.ncard + 2*n = 2*(n:ℝ)^2+1 := by
    have a : B ∪ V = D := Set.sdiff_union_of_subset incl
    have d : Disjoint B V := Set.disjoint_left.mpr fun _ u v => u.2 v
    have e : D.ncard = B.ncard + V.ncard := by
      have u := Set.ncard_union_eq d ((diamond_fin n).subset Set.sdiff_subset)
        ((diamond_fin n).subset incl)
      rwa [a] at u
    have q := diamond n hn
    rw [show {c : ℤ × ℤ | c.1.natAbs+c.2.natAbs < n} = D from rfl,e] at q
    exact_mod_cast q
  have z : (1:ℝ) ≤ n := by exact_mod_cast hn
  have small : (B.ncard:ℝ) + 2*n ≤ ε*(n:ℝ)^2 := by
    apply absorb n M C (Nat.primeCounting ((2*n+3)^2)) _ z hM (by positivity)
      (by positivity) ε hm.le
    · apply (le_div_iff₀' ha).mp
      rw [div_mul_eq_mul_div] at few
      exact few
    · exact_mod_cast hB
  change |(V.ncard:ℝ) - 2*(n:ℝ)^2| ≤ ε*(n:ℝ)^2
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) B.ncard]

end
end OMA.R_oeis_a341672_R1_H1_R1
