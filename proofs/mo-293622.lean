import OMAStatements.S_mo_293622

-- Problem: Set version of ramsey type problem (MathOverflow 293622)
-- Credit: @yuka30240
-- Use half-circle colors. Each block resists all quadratic perturbations,
-- while later blocks are nearly quadratic on any copy of an earlier cube.

-- Third differences on disjoint sets and modular distance.
noncomputable section
namespace BlockEntropy
variable {I : Type} [Fintype I] [DecidableEq I]

def diff3 (f : Finset I → ℝ) (s a b c : Finset I) : ℝ :=
  f (s ∪ a ∪ b ∪ c) - f (s ∪ a ∪ b) - f (s ∪ a ∪ c) - f (s ∪ b ∪ c) +
  f (s ∪ a) + f (s ∪ b) + f (s ∪ c) - f s

def Small (f : Finset I → ℝ) (δ : ℝ) : Prop :=
  ∀ s a b c, Disjoint s a → Disjoint s b → Disjoint s c →
    Disjoint a b → Disjoint a c → Disjoint b c → |diff3 f s a b c| ≤ δ

def sectionAt {R : ℕ} (S : Finset (Fin R × I)) (i : Fin R) : Finset I :=
  Finset.univ.filter fun x => (i,x) ∈ S

def Arc (r x : ℝ) : Prop := ∃ n : ℤ, |x - n| ≤ r

end BlockEntropy
end

-- Activate a separate witness in each copy, preserving zero third differences.
noncomputable section
namespace BlockEntropy
open Finset
variable {I J : Type} [DecidableEq I] [DecidableEq J]
lemma smallPull (P : Finset J → ℝ) (hp : Small P 0) (u : Finset I → Finset J)
    (hu : ∀ s t, u (s ∪ t) = u s ∪ u t) (hd : ∀ s t, Disjoint s t → Disjoint (u s) (u t)) :
    Small (fun s => P (u s)) 0 := by
  intro s a b c h1 h2 h3 h4 h5 h6
  simp only [diff3,hu]
  exact hp _ _ _ _ (hd _ _ h1) (hd _ _ h2) (hd _ _ h3) (hd _ _ h4) (hd _ _ h5) (hd _ _ h6)

variable {R : ℕ} [Fintype I]
def active (x : Fin R → Finset I) (S : Finset (Fin R)) : Finset (Fin R × I) :=
  univ.filter fun p => p.1 ∈ S ∧ p.2 ∈ x p.1

def place (i : Fin R) (s : Finset I) : Finset (Fin R × I) :=
  univ.filter fun p => p.1 = i ∧ p.2 ∈ s

lemma placeSmall (P : Finset (Fin R × I) → ℝ) (hp : Small P 0) (i : Fin R) :
    Small (fun s => P (place i s)) 0 := by
  apply smallPull P hp
  · intro s t; ext p; simp [place,and_or_left]
  · intro s t hd
    simp only [disjoint_left,place,mem_filter,mem_univ,true_and] at *
    exact fun _ h k => hd h.2 k.2

lemma activeSmall (P : Finset (Fin R × I) → ℝ) (hp : Small P 0) (x : Fin R → Finset I) :
    Small (fun s => P (active x s)) 0 := by
  apply smallPull P hp
  · intro s t; ext p; simp [active,or_and_right]
  · intro s t hd
    simp only [disjoint_left,active,mem_filter,mem_univ,true_and] at *
    exact fun _ h k => hd h.1 k.1

lemma evalActive (x : Fin R → Finset I) (s : Finset (Fin R)) (i : Fin R) :
    sectionAt (active x s) i = if i ∈ s then x i else ∅ := by
  ext j; by_cases h : i ∈ s <;> simp [sectionAt,active,h]

def evalF (f : Finset I → ℝ) (P : Finset (Fin R × I) → ℝ) (x : Fin R → Finset I)
    (s : Finset (Fin R)) := (∑ i, f (sectionAt (active x s) i)) + P (active x s)

lemma evalForm (f : Finset I → ℝ) (P : Finset (Fin R × I) → ℝ) (x : Fin R → Finset I)
    (s : Finset (Fin R)) : evalF f P x s =
      (∑ _i : Fin R, f ∅) + (∑ i ∈ s, (f (x i) - f ∅)) + P (active x s) := by
  unfold evalF
  congr 1
  have eq (i : Fin R) : f (sectionAt (active x s) i) = f ∅ + (if i ∈ s then f (x i) - f ∅ else 0) := by
    rw [evalActive]; split <;> ring
  simp_rw [eq]
  rw [sum_add_distrib,← sum_filter]
  simp

lemma evalSmall (f : Finset I → ℝ) (P : Finset (Fin R × I) → ℝ) (hp : Small P 0)
    (x : Fin R → Finset I) : Small (evalF f P x) 0 := by
  intro s a b c h1 h2 h3 h4 h5 h6
  have h := activeSmall P hp x s a b c h1 h2 h3 h4 h5 h6
  simp only [diff3,abs_nonpos_iff] at h ⊢
  simp only [evalForm, sum_union h1,sum_union h2,sum_union h3,
    sum_union (disjoint_union_left.mpr ⟨h2,h4⟩),sum_union (disjoint_union_left.mpr ⟨h3,h5⟩),
    sum_union (disjoint_union_left.mpr ⟨h3,h6⟩),sum_union (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨h3,h5⟩,h6⟩)]
  linarith

lemma evalSingle (f : Finset I → ℝ) (P : Finset (Fin R × I) → ℝ) (x : Fin R → Finset I)
    (i : Fin R) : evalF f P x {i} - evalF f P x ∅ = f (x i) - f ∅ + P (place i (x i)) - P (place i ∅) := by
  have ea : active x {i} = place i (x i) := by
    ext p; simp [active,place]; intro e; rw [e]
  have eb : active x ∅ = place i ∅ := by ext p; simp [active,place]
  rw [evalForm,evalForm,ea,eb,sum_singleton,sum_empty];ring
end BlockEntropy
end

-- Compactness turns the infinite obstruction into a finite test.
noncomputable section
namespace BlockEntropy
open scoped Pointwise
lemma arc_closed (r : ℝ) : IsClosed {x | Arc r x} := by
  have h : {x | Arc r x} = Set.range ((↑) : ℤ → ℝ) + Set.Icc (-r) r := by
    ext x
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨z,⟨z,rfl⟩,x-z,abs_le.mp hz,by ring⟩
    · rintro ⟨_,⟨z,rfl⟩,y,hy,rfl⟩
      exact ⟨z,by rw [add_sub_cancel_left]; exact abs_le.mpr hy⟩
  rw [h]
  exact Real.isClosed_range_intCast.add_right_of_isCompact isCompact_Icc

lemma Arc.shift {r x y : ℝ} (h : Arc r x) (z : ℤ) (e : y = x + z) : Arc r y := by
  obtain ⟨n,hn⟩ := h
  refine ⟨n+z,?_⟩
  rw [e,Int.cast_add,add_sub_add_right_eq_sub]; exact hn

lemma Arc.add {r s x y : ℝ} (h : Arc r x) (h' : Arc s y) : Arc (r+s) (x+y) := by
  obtain ⟨m,hm⟩ := h
  obtain ⟨n,hn⟩ := h'
  refine ⟨m+n,?_⟩
  rw [Int.cast_add, show x+y-(m+n:ℝ) = (x-m)+(y-n) by ring]
  exact (abs_add_le _ _).trans (add_le_add hm hn)

lemma Arc.mono {r s x : ℝ} (h : Arc r x) (e : r ≤ s) : Arc s x := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,hn.trans e⟩

def seq2 (g a b : ℝ) (t : ℕ) := g + t*a + t*((t:ℝ)-1)*b

lemma finiteArc (L : ℕ) (all : ∀ g a b : ℝ, (∀ t, Arc (27/100) (seq2 g a b t)) →
    ∃ z : ℤ, (z:ℝ) = L*a) :
    ∃ M : ℕ, 2 ≤ M ∧ ∀ g a b : ℝ, (∀ t ≤ M, Arc (27/100) (seq2 g a b t)) → Arc (1/32) (L*a) := by
  let I := Set.Icc (0:ℝ) 1
  let box := I ×ˢ I ×ˢ I
  let S (m : ℕ) := box ∩ ({p : ℝ × ℝ × ℝ | ∀ z : ℤ, 1/32 ≤ |L*p.2.1-z|} ∩
    {p | ∀ t ≤ m+2, Arc (27/100) (seq2 p.1 p.2.1 p.2.2 t)})
  have hc : IsCompact box := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have cl (m) : IsClosed (S m) := by
    apply hc.isClosed.inter
    apply IsClosed.inter
    · simp only [Set.ofPred_forall]
      exact isClosed_iInter fun z => isClosed_le continuous_const (by fun_prop)
    · simp only [Set.ofPred_forall]
      apply isClosed_iInter; intro t
      apply isClosed_iInter; intro _
      exact (arc_closed _).preimage (f := fun p : ℝ × ℝ × ℝ => seq2 p.1 p.2.1 p.2.2 t) (by unfold seq2; fun_prop)
  by_contra bad
  have ex (m : ℕ) : (S m).Nonempty := by
    have hh : ¬∀ g a b : ℝ, (∀ t ≤ m+2, Arc (27/100) (seq2 g a b t)) → Arc (1/32) (L*a) := fun h => bad ⟨m+2,by omega,h⟩
    push Not at hh
    obtain ⟨g,a,b,h,na⟩ := hh
    have mem (x : ℝ) : x - ⌊x⌋ ∈ I := ⟨sub_nonneg.mpr (Int.floor_le _),by linarith [Int.lt_floor_add_one x]⟩
    refine ⟨(g-⌊g⌋,a-⌊a⌋,b-⌊b⌋),⟨mem g,mem a,mem b⟩,?_,?_⟩
    · intro z
      change 1/32 ≤ |L*(a-⌊a⌋)-z|
      by_contra! he
      exact na ((show Arc (1/32) (L*(a-⌊a⌋)) from ⟨z,he.le⟩).shift ((L:ℤ)*⌊a⌋) (by push_cast;ring))
    · intro t ht
      apply (h t ht).shift (-⌊g⌋-t*⌊a⌋-t*((t:ℤ)-1)*⌊b⌋)
      dsimp only [seq2]; push_cast; try simp only [Int.fract]
      ring
  have dec (m) : S (m+1) ⊆ S m := by
    rintro p ⟨hp,hz,ht⟩
    exact ⟨hp,hz,fun t h => ht t (by omega)⟩
  obtain ⟨p,hp⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed S dec ex
    (hc.of_isClosed_subset (cl 0) Set.inter_subset_left) cl
  have hh := Set.mem_iInter.mp hp
  obtain ⟨z,hz⟩ := all p.1 p.2.1 p.2.2 (fun t => (hh t).2.2 t (by omega))
  have ht := (hh 0).2.1 z
  rw [hz,sub_self,abs_zero] at ht
  norm_num at ht
end BlockEntropy
end

-- One-sided bounded partial sums and an arc detector.
noncomputable section
namespace BlockEntropy
open Real Finset

def Low (f : ℕ → ℝ) : Prop := ∃ C : ℝ, ∀ n : ℕ, ∑ i ∈ range n, f i ≤ C
lemma Low.add {f g : ℕ → ℝ} (a : Low f) (b : Low g) : Low (fun n => f n + g n) := by
  obtain ⟨c,h⟩ := a
  obtain ⟨d,k⟩ := b
  exact ⟨c+d,fun n => by rw [sum_add_distrib]; exact add_le_add (h n) (k n)⟩
lemma Low.sumL {ι : Type} (s : Finset ι) (f : ι → ℕ → ℝ) (h : ∀ i ∈ s, Low (f i)) : Low (fun n => ∑ i ∈ s, f i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (mem_insert_of_mem hj))
lemma Low.impossible {f : ℕ → ℝ} (a : Low f) (b : ∀ n, 1 ≤ f n) : False := by
  obtain ⟨c,h⟩ := a
  obtain ⟨n,hn⟩ := exists_nat_gt c
  have t := sum_le_sum (s := range n) (fun i _ => b i)
  simp at t
  exact hn.not_ge (t.trans (h n))

lemma linLow (a b c : ℝ) (ha : ¬∃ z : ℤ, (z:ℝ) = a) :
    Low (fun n => c * cos (2*π*(n*a+b))) := by
  have hs : sin (π*a) ≠ 0 := by
    intro e
    obtain ⟨z,hz⟩ := Real.sin_eq_zero_iff.mp e
    exact ha ⟨z,mul_right_cancel₀ pi_pos.ne' (by rw [hz,mul_comm])⟩
  let F (n : ℕ) := c / (2*sin (π*a)) * sin (2*π*(n*a+b)-π*a)
  have eq (n : ℕ) : c * cos (2*π*(n*a+b)) = F (n+1) - F n := by
    unfold F
    push_cast
    rw [show 2*π*(((n:ℝ)+1)*a+b)-π*a = 2*π*(n*a+b)+π*a by ring,sin_add,sin_sub]
    field_simp
    ring
  refine ⟨|c / (2*sin (π*a))| - F 0,fun n => ?_⟩
  simp_rw [eq]
  rw [Finset.sum_range_sub]
  refine sub_le_sub ?_ le_rfl
  unfold F
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))

lemma arcTrig {x : ℝ} (h : Arc (27/100) x) : 1/4 ≤ cos (2*π*x) - 1/2*cos (2*π*(2*x)) := by
  obtain ⟨z,hz⟩ := h
  have he : -(1/6) ≤ cos (2*π*x) := by
    rw [← cos_sub_int_mul_two_pi _ z, show 2*π*x-z*(2*π) = 2*π*(x-z) by ring, ← Real.cos_abs]
    have h1 : |2*π*(x-z)| ≤ π/2+π/25 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2*π)]
      nlinarith [Real.pi_pos]
    refine le_trans ?_ (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h1)
    rw [cos_add,cos_pi_div_two,sin_pi_div_two]
    linarith [sin_le (by positivity : (0:ℝ) ≤ π/25),Real.pi_lt_four]
  rw [show 2*π*(2*x) = 2*(2*π*x) by ring,cos_two_mul]
  nlinarith [Real.cos_le_one (2*π*x)]
end BlockEntropy
end

-- Eliminate the quadratic term and bound the linear denominator.
noncomputable section
namespace BlockEntropy
open Real Finset

lemma linArc (g a : ℝ) (h : ∀ t : ℕ, Arc (27/100) (g + t*a)) :
    ∃ z : ℤ, (z:ℝ) = 2*a := by
  by_contra hn
  have hn1 : ¬∃ z : ℤ, (z:ℝ) = a := by
    rintro ⟨z,rfl⟩
    exact hn ⟨2*z,by push_cast; ring⟩
  apply ((linLow a g 4 hn1).add (linLow (2*a) (2*g) (-2) hn)).impossible
  intro n
  have e := arcTrig (h n)
  rw [show (n:ℝ)*a+g = g+n*a by ring,show (n:ℝ)*(2*a)+2*g=2*(g+n*a) by ring]
  linarith

lemma linOfQuad (g a b : ℝ) (h : ∀ t : ℕ, Arc (27/100) (g+t*a+t*((t:ℝ)-1)*b))
    (q : ℕ) (hq : 0 < q) (hq' : q ≤ 400) (z : ℤ) (hz : (z:ℝ) = q*b) :
    ∃ m : ℤ, (m:ℝ) = (2 * Nat.factorial 400 : ℕ)*a := by
  have hh (t : ℕ) : Arc (27/100) (g+t*((q:ℝ)*a)) := by
    obtain ⟨v,hv⟩ := h (t*q)
    refine ⟨v-(t:ℤ)*((t:ℤ)*q-1)*z,?_⟩
    push_cast at hv ⊢
    rw [hz,show g + (t:ℝ)*(q*a) - (v - t*(t*q-1)*(q*b)) =
      g+t*q*a+t*q*(t*q-1)*b-v by ring]
    exact hv
  obtain ⟨r,hr⟩ := linArc g _ hh
  obtain ⟨u,hu⟩ := Nat.dvd_factorial hq hq'
  refine ⟨r*u,?_⟩
  rw [hu]
  push_cast
  rw [hr];ring
end BlockEntropy
end

-- Short-shift correlations force a small denominator for the quadratic term.
noncomputable section
namespace BlockEntropy
open Real Finset

lemma energy (s : Finset ℕ) (a : ℕ → ℝ) :
    (∑ i ∈ s, cos (a i)) ^ 2 ≤ ∑ i ∈ s, ∑ j ∈ s, cos (a i - a j) := by
  have h : (∑ i ∈ s, cos (a i))^2 + (∑ i ∈ s, sin (a i))^2 =
      ∑ i ∈ s, ∑ j ∈ s, cos (a i - a j) := by
    simp only [cos_sub,sum_add_distrib,← mul_sum,← sum_mul,sq]
  rw [← h]
  exact le_add_of_nonneg_right (sq_nonneg _)

def prog (g a b : ℝ) (t : ℕ) := g + t*a + t*((t:ℝ)-1)*b

def Reson (b : ℝ) := ∃ q : ℕ, 0 < q ∧ q ≤ 400 ∧ ∃ z : ℤ, (z:ℝ) = q*b

lemma corrLow (g a b : ℝ) (hb : ¬Reson b) (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 2) :
    Low (fun n => (∑ i ∈ range 100, cos (2*π*(k*prog g a b (n+i)))) ^ 2 - 100) := by
  let A (n i : ℕ) := 2*π*(k*prog g a b (n+i))
  let F (i j n : ℕ) := cos (A n i - A n j) - (if i = j then 1 else 0)
  have off (i j : ℕ) (hi : i < 100) (hj : j < 100) (hne : j < i) : Low (F i j) := by
    let q : ℕ := 2*k*(i-j)
    have hq : (q:ℝ) = 2*k*((i:ℝ)-j) := by unfold q; rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hne.le]; norm_num
    have hq' : q ≤ 400 := by
      unfold q
      exact (Nat.mul_le_mul (show 2*k ≤ 4 by omega) (show i-j ≤ 100 by omega))
    have hn : ¬∃ z : ℤ, (z:ℝ) = (q:ℝ)*b := fun e => hb ⟨q, Nat.mul_pos (by omega) (by omega), hq',e⟩
    have H := linLow _ (k*(prog g a b i - prog g a b j)) 1 hn
    have he : F i j = (fun n : ℕ => 1 * cos (2*π*(n*((q:ℝ)*b)+k*(prog g a b i - prog g a b j)))) := by
      funext n
      simp only [F,if_neg (ne_of_gt hne),sub_zero,one_mul,A,hq,prog,Nat.cast_add]
      congr 1
      ring
    rw [he]; exact H
  have allf (i) (hi : i ∈ range 100) (j) (hj : j ∈ range 100) : Low (F i j) := by
    rw [mem_range] at hi hj
    rcases lt_trichotomy j i with h|h|h
    · exact off i j hi hj h
    · subst j; exact ⟨0,by simp [F]⟩
    · have eq : F i j = F j i := by
        funext n
        simp only [F,if_neg (ne_of_lt h),if_neg (ne_of_gt h),sub_zero]
        rw [← Real.cos_neg,neg_sub]
      rw [eq]; exact off j i hj hi h
  obtain ⟨C,hC⟩ := Low.sumL (range 100) (fun i n => ∑ j ∈ range 100, F i j n)
    (fun i hi => Low.sumL _ _ (allf i hi))
  refine ⟨C,fun n => le_trans (sum_le_sum ?_) (hC n)⟩
  intro m _
  have e : (∑ i ∈ range 100, ∑ j ∈ range 100, if i=j then (1:ℝ) else 0) = 100 := by
    rw [sum_congr rfl (g := fun _ => (1:ℝ)) (fun i hi => by simp [hi])]; norm_num
  simp only [F,sum_sub_distrib,e]
  exact sub_le_sub (energy _ (A m)) le_rfl

lemma resonant (g a b : ℝ) (h : ∀ t, Arc (27/100) (prog g a b t)) : Reson b := by
  by_contra hn
  apply ((corrLow g a b hn 1 le_rfl (by decide)).add (corrLow g a b hn 2 (by decide) le_rfl)).impossible
  intro n
  have hh := sum_le_sum (s := range 100) (fun i _ => arcTrig (h (n+i)))
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul] at hh
  norm_num only [Nat.cast_ofNat, Nat.cast_one, one_mul]
  norm_num only [Nat.cast_ofNat] at hh
  generalize (∑ i ∈ range 100, cos (2*π*prog g a b (n+i))) = x at *
  generalize (∑ i ∈ range 100, cos (2*π*(2*prog g a b (n+i)))) = y at *
  nlinarith [sq_nonneg (x-20),sq_nonneg (y+10)]
end BlockEntropy
end

-- The progression test.
noncomputable section
namespace BlockEntropy

theorem circle : ∃ L M : ℕ, 0 < L ∧ 2 ≤ M ∧ ∀ g a b : ℝ,
    (∀ t ≤ M, Arc (27/100) (seq2 g a b t)) → Arc (1/32) (L*a) := by
  have he (g a b : ℝ) (h : ∀ t, Arc (27/100) (seq2 g a b t)) :
      ∃ z : ℤ, (z:ℝ) = (2 * Nat.factorial 400 : ℕ)*a := by
    obtain ⟨q,hq,hq',z,hz⟩ := resonant g a b h
    exact linOfQuad g a b h q hq hq' z hz
  obtain ⟨M,hM,h⟩ := finiteArc _ he
  exact ⟨_,M,Nat.mul_pos (by decide) (Nat.factorial_pos _),hM,h⟩
end BlockEntropy
end

-- A scalar quadratic with nearly homogeneous coefficients is close to a progression.
noncomputable section
namespace BlockEntropy
open Finset
variable {I : Type} [DecidableEq I]

def single (F : Finset I → ℝ) (i : I) := F {i} - F ∅
def pairCost (F : Finset I → ℝ) (i j : I) := F {i,j} - F {i} - F {j} + F ∅

lemma increment (F : Finset I → ℝ) (hF : Small F 0) (i : I) (s : Finset I) (hi : i ∉ s) :
    F (insert i s) - F s = single F i + ∑ j ∈ s, pairCost F i j := by
  induction s using Finset.induction_on with
  | empty => simp [single]
  | @insert j s hj ih =>
    simp only [mem_insert,not_or] at hi
    have h := hF ∅ {i} {j} s (by simp) (by simp) (by simp) (by simp [hi.1])
      (by simp [hi.2]) (by simp [hj])
    simp only [abs_nonpos_iff,diff3,empty_union,singleton_union,insert_union] at h
    rw [sum_insert hj]
    unfold pairCost at *
    linarith [ih hi.2]

lemma arcSum (f : I → ℝ) (r : ℝ) (s : Finset I) (h : ∀ j ∈ s, Arc r (f j)) :
    Arc (s.card * r) (∑ j ∈ s, f j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert j s hj ih =>
    rw [sum_insert hj,card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
    exact (h j (by simp)).add (ih fun i hi => h i (mem_insert_of_mem hi))

lemma nearProg (F : Finset I → ℝ) (hF : Small F 0) (a b r : ℝ) (hr : 0 ≤ r)
    (s : Finset I) (ha : ∀ i ∈ s, Arc r (a - single F i))
    (hb : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Arc r (b - pairCost F i j)) :
    Arc ((s.card:ℝ)^2*r) (seq2 (F ∅) a (b/2) s.card - F s) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp [seq2]⟩
  | @insert i s hi ih =>
    have old := ih (fun j hj => ha j (mem_insert_of_mem hj))
      (fun j hj k hk => hb j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
    have e := arcSum (fun j => b - pairCost F i j) r s (fun j hj => hb i (by simp) j (mem_insert_of_mem hj)
      (fun he => hi (he.symm ▸ hj)))
    have u := old.add ((ha i (by simp)).add e)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul] at u
    rw [card_insert_of_notMem hi]
    have eq := increment F hF i s hi
    have tmp : seq2 (F ∅) a (b/2) (s.card+1) - F (insert i s) =
        seq2 (F ∅) a (b/2) s.card - F s + (a - single F i +
        (s.card*b - ∑ j ∈ s, pairCost F i j)) := by
      unfold seq2; push_cast; linarith
    rw [tmp]
    exact u.mono (by push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) hr])
end BlockEntropy
end

-- Finite quantization modulo one.
noncomputable section
namespace BlockEntropy

lemma tint (r : ℝ) (hr : 0 < r) : ∃ N : ℕ, ∃ c : ℝ → Fin (N+1),
    ∀ x y : ℝ, c x = c y → Arc r (x-y) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (1/r)
  have h1 := (div_lt_iff₀ hr).mp hN
  have hpos : (0:ℝ) < N := lt_trans (by positivity) hN
  let k (x : ℝ) := ⌊(N:ℝ)*Int.fract x⌋₊
  have h (x : ℝ) : (k x:ℝ) ≤ N*Int.fract x := Nat.floor_le (mul_nonneg hpos.le (Int.fract_nonneg _))
  have H (x : ℝ) : N*Int.fract x < (k x:ℝ)+1 := Nat.lt_floor_add_one _
  have hk (x) : k x < N+1 := by
    have hlt := (h x).trans_lt (mul_lt_of_lt_one_right hpos (Int.fract_lt_one _))
    exact Nat.lt_succ_of_lt (by exact_mod_cast hlt)
  refine ⟨N,fun x => ⟨k x,hk x⟩,?_⟩
  intro x y he
  have e : k x = k y := congrArg Fin.val he
  have hx := h x
  have hx' := H x
  rw [e] at hx hx'
  have hy := h y
  have hy' := H y
  simp only [Int.fract] at hx hx' hy hy'
  refine ⟨⌊x⌋-⌊y⌋,?_⟩
  rw [Int.cast_sub, abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ hpos
    linarith
  · apply le_of_mul_le_mul_left _ hpos
    linarith
end BlockEntropy
end

-- Thin a complete graph, then use pigeonhole on vertex colors.
namespace BlockEntropy
open Finset
variable {I K : Type} [DecidableEq I] [Fintype K] [DecidableEq K] [Nonempty K]

lemma manySame (s : Finset I) (f : I → K) (m : ℕ) (h : Fintype.card K * m ≤ s.card) :
    ∃ c : K, ∃ t ⊆ s, m ≤ t.card ∧ ∀ i ∈ t, f i = c := by
  obtain ⟨c,_,hc⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    (fun i (_ : i ∈ s) => mem_univ (f i)) univ_nonempty (by simpa using h : (univ : Finset K).card * m ≤ s.card)
  exact ⟨c,_,filter_subset _ _,hc,fun _ hi => (mem_filter.mp hi).2⟩

def bound (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => k * bound k m + 1

lemma thinning (s : Finset I) (f : I → I → K) (sym : ∀ i j, f i j = f j i)
    (m : ℕ) (hs : bound (Fintype.card K) m ≤ s.card) :
    ∃ t ⊆ s, m ≤ t.card ∧ ∃ e : I → K, ∀ i ∈ t, ∀ j ∈ t, i ≠ j → f i j = e i ∨ f i j = e j := by
  induction m generalizing s with
  | zero => exact ⟨∅,empty_subset _,by simp,fun _ => Classical.arbitrary K,by simp⟩
  | succ m ih =>
    rw [bound] at hs
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < s.card)
    obtain ⟨c,u,hu,sz,hc⟩ := manySame (s.erase a) (f a) (bound (Fintype.card K) m)
      (by rw [card_erase_of_mem ha];omega)
    obtain ⟨t,ht,st,e,he⟩ := ih u sz
    have he' : t ⊆ s.erase a := ht.trans hu
    have hn (i) (hi : i ∈ t) : i ≠ a := (mem_erase.mp (he' hi)).1
    have an : a ∉ t := fun h => hn a h rfl
    refine ⟨insert a t,insert_subset ha (he'.trans (erase_subset _ _)),by rw [card_insert_of_notMem an];omega,
      fun i => if i = a then c else e i,?_⟩
    intro i hi j hj hij
    rcases mem_insert.mp hi with rfl|hit
    · left; simp only [if_true]; exact hc j (ht ((mem_insert.mp hj).resolve_left (Ne.symm hij)))
    rcases mem_insert.mp hj with hja|hjt
    · right; subst j; simp only [if_true]; rw [sym]; exact hc i (ht hit)
    simp only [if_neg (hn i hit),if_neg (hn j hjt)]
    exact he i hit j hjt hij

theorem homogeneous (K : Type) [Fintype K] [DecidableEq K] [Nonempty K] (m : ℕ) :
    ∃ R : ℕ, 0 < R ∧ ∀ (a : Fin R → K) (b : Fin R → Fin R → K), (∀ i j, b i j = b j i) →
      ∃ t : Finset (Fin R), m ≤ t.card ∧ ∃ c d : K, (∀ i ∈ t, a i = c) ∧
        ∀ i ∈ t, ∀ j ∈ t, i ≠ j → b i j = d := by
  let n := Fintype.card (K × K) * m
  refine ⟨bound (Fintype.card K) n + 1, Nat.succ_pos _,?_⟩
  intro a b sym
  obtain ⟨s,_,hs,e,he⟩ := thinning univ b sym n (by rw [card_univ,Fintype.card_fin];omega)
  obtain ⟨⟨c,d⟩,t,ht,st,H⟩ := manySame s (fun i => (a i,e i)) m hs
  refine ⟨t,st,c,d,fun i hi => congrArg Prod.fst (H i hi),?_⟩
  intro i hi j hj ne
  exact (he i (ht hi) j (ht hj) ne).elim (fun h => h.trans (congrArg Prod.snd (H i hi)))
    (fun h => h.trans (congrArg Prod.snd (H j hj)))
end BlockEntropy

-- The number of copies is independent of the number of bits in each copy.
noncomputable section
namespace BlockEntropy
open Finset

theorem repetition : ∃ L R : ℕ, 0 < L ∧ 0 < R ∧ ∀ {I : Type} [Fintype I] [DecidableEq I]
    (f : Finset I → ℝ), (∀ Q : Finset I → ℝ, Small Q 0 → ∃ x, ¬Arc (1/32) ((L : ℝ) * (f x - f ∅ + Q x - Q ∅))) →
    ∀ P : Finset (Fin R × I) → ℝ, Small P 0 → ¬ ∀ S, Arc (26/100) ((∑ i, f (sectionAt S i)) + P S) := by
  classical
  obtain ⟨L,M,hL,hM,hm⟩ := circle
  have mp : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  let r : ℝ := (1/100) / (M:ℝ)^2
  have rp : 0 < r := by unfold r; positivity
  obtain ⟨N,c,hc⟩ := tint r rp
  obtain ⟨R,hR,hr⟩ := homogeneous (Fin (N+1)) M
  refine ⟨L,R,hL,hR,?_⟩
  intro I _ _ f hf P hp hbad
  choose x hx using fun i => hf _ (placeSmall P hp i)
  let F := evalF f P x
  have hF : Small F 0 := evalSmall f P hp x
  have hab (s) : Arc (26/100) (F s) := hbad (active x s)
  have sym (i j : Fin R) : c (pairCost F i j) = c (pairCost F j i) := by
    unfold pairCost
    rw [Finset.pair_comm i j];congr 1;ring
  obtain ⟨S,hS,d,e,hd,he⟩ := hr (fun i => c (single F i)) (fun i j => c (pairCost F i j)) sym
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < S.card)
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (S.erase i).card by rw [card_erase_of_mem hi]; omega)
  have hij := mem_erase.mp hj
  let a := single F i
  let b := pairCost F i j
  have no : ¬Arc (1/32) ((L:ℝ)*a) := by
    unfold a single F
    rw [evalSingle]
    exact hx i
  apply no
  apply hm (F ∅) a (b/2)
  intro t ht
  obtain ⟨s,hs,st⟩ := exists_subset_card_eq (ht.trans hS)
  have u := nearProg F hF a b r rp.le s
    (fun k hk => hc _ _ ((hd i hi).trans (hd k (hs hk)).symm))
    (fun k hk l hl nkl => hc _ _ ((he i hi j hij.2 (Ne.symm hij.1)).trans (he k (hs hk) l (hs hl) nkl).symm))
  rw [st] at u
  have v := u.add (hab s)
  rw [sub_add_cancel] at v
  apply v.mono
  have ht' : (t:ℝ)^2 ≤ (M:ℝ)^2 := by gcongr
  have hh : (M:ℝ)^2*r = 1/100 := by unfold r; field_simp
  linarith [mul_le_mul_of_nonneg_right ht' rp.le]
end BlockEntropy
end

-- Choose later tolerances to protect all the earlier blocks.
noncomputable section
namespace BlockEntropy
open Finset

structure Stage where
  Idx : Type
  [ft : Fintype Idx]
  [de : DecidableEq Idx]
  [ne : Nonempty Idx]
  val : Finset Idx → ℝ
  good : ∀ P : Finset Idx → ℝ, Small P 0 → ¬ ∀ s, Arc (26/100) (val s + P s)

instance stageFinite (b : Stage) : Fintype b.Idx := b.ft
instance stageDec (b : Stage) : DecidableEq b.Idx := b.de
instance stageInhabited (b : Stage) : Nonempty b.Idx := b.ne

def Supply := ∀ δ : ℝ, 0 < δ → ∃ b : Stage, Small b.val δ

def Stage.size (b : Stage) : ℕ := Fintype.card b.Idx

lemma Stage.pos (b : Stage) : 0 < b.size := Fintype.card_pos

lemma stages (h : Supply) : ∃ (b : ℕ → Stage) (u : ℕ → ℝ),
    (∀ n, 0 < u n) ∧ (∀ n, u (n+1) ≤ u n / 2) ∧
    (∀ n, (b n).size ^ 2 * u (n+1) ≤ (1/100:ℝ)) ∧
    ∀ n, Small (b n).val (u n / 2) := by
  let P := {r : ℝ // 0 < r}
  have e (r : P) := h (r.val / 2) (half_pos r.property)
  choose A p using e
  let step : P → P := fun r =>
    ⟨min (r.val/2) (1/100 / ((A r).size : ℝ)^2),
      lt_min (half_pos r.property) (by have := (A r).pos; positivity)⟩
  let w : ℕ → P := Nat.rec (motive := fun _ => P) ⟨1,by norm_num⟩ fun _ r => step r
  refine ⟨fun n => A (w n),fun n => (w n).val,fun n => (w n).property,
    fun n => min_le_left _ _,?_,fun n => p (w n)⟩
  intro n
  have hp := (A (w n)).pos
  have hpos : 0 < ((A (w n)).size : ℝ)^2 := by positivity
  rw [mul_comm,← le_div_iff₀ hpos]
  exact min_le_right _ _

lemma telescope {n : ℕ} (u : ℕ → ℝ) (hu : ∀ i, 0 < u i)
    (hd : ∀ i, u (i+1) ≤ u i/2) (k : Fin n) :
    (∑ i : Fin n, if k < i then u i.val/2 else 0) ≤ u (k.val + 1) := by
  let v := fun i => u (max (k.val + 1) i)
  calc
    _ ≤ ∑ i : Fin n, (v i.val - v (i.val+1)) := by
      apply sum_le_sum
      intro i _
      split
      · next h =>
        have t : k.val + 1 ≤ i.val := h
        simp only [v,max_eq_right t,max_eq_right (Nat.le_succ_of_le t)]
        linarith [hd i.val]
      · next h =>
        have t : i.val ≤ k.val := Fin.le_def.mp (le_of_not_gt h)
        simp only [v,max_eq_left (Nat.le_succ_of_le t),max_eq_left (Nat.succ_le_succ t),sub_self,le_refl]
    _ = v 0 - v n := by
      rw [← Finset.sum_range_sub' v n,Finset.sum_range]
    _ ≤ _ := by
      have e : v 0 = u (k.val + 1) := by simp [v]
      rw [e]
      exact sub_le_self _ (hu _).le
end BlockEntropy
end

-- Restriction to a legal cube and sums of copies.
noncomputable section
namespace BlockEntropy
open Finset
variable {I J W : Type} [DecidableEq I] [DecidableEq J] [DecidableEq W]

lemma small_map (f : Finset J → ℝ) {δ : ℝ} (h : Small f δ)
    (p : Finset W → Finset J) (hp : ∀ s t, p (s ∪ t) = p s ∪ p t)
    (hd : ∀ s t, Disjoint s t → Disjoint (p s) (p t))
    (q : Finset I → Finset W) (hq : ∀ s t, q (s ∪ t) = q s ∪ q t)
    (hqd : ∀ s t, Disjoint s t → Disjoint (q s) (q t))
    (r : Finset W) (hr : ∀ s, Disjoint r (q s)) :
    Small (fun s => f (p (r ∪ q s))) δ := by
  intro s a b c sa sb sc ab ac bc
  have k := h (p (r ∪ q s)) (p (q a)) (p (q b)) (p (q c))
    (hd _ _ (disjoint_union_left.mpr ⟨hr _,hqd _ _ sa⟩))
    (hd _ _ (disjoint_union_left.mpr ⟨hr _,hqd _ _ sb⟩))
    (hd _ _ (disjoint_union_left.mpr ⟨hr _,hqd _ _ sc⟩))
    (hd _ _ (hqd _ _ ab)) (hd _ _ (hqd _ _ ac)) (hd _ _ (hqd _ _ bc))
  simpa only [diff3,hq,hp,union_assoc] using k

lemma small_sum {α : Type} (s : Finset α) (f : α → Finset I → ℝ) (δ : α → ℝ)
    (h : ∀ i ∈ s, Small (f i) (δ i)) : Small (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, δ i) := by
  intro t a b c ta tb tc ab ac bc
  simp only [diff3,← sum_sub_distrib,← sum_add_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => h i hi t a b c ta tb tc ab ac bc)

variable [Fintype I] [Fintype J]

def pullSet (e : J → W) (s : Finset W) : Finset J := univ.filter fun x => e x ∈ s

omit [DecidableEq J] in
lemma mem_pullSet {e : J → W} {s : Finset W} {x : J} : x ∈ pullSet e s ↔ e x ∈ s := by
  simp [pullSet]

lemma pullSet_union (e : J → W) (s t : Finset W) :
    pullSet e (s ∪ t) = pullSet e s ∪ pullSet e t := by
  ext; simp [mem_pullSet]

omit [DecidableEq J] in
lemma pullSet_disj (e : J → W) (s t : Finset W) (h : Disjoint s t) :
    Disjoint (pullSet e s) (pullSet e t) := by
  exact disjoint_left.mpr fun x hx hy => disjoint_left.mp h (mem_pullSet.mp hx) (mem_pullSet.mp hy)

omit [Fintype I] in
lemma small_pull (f : Finset J → ℝ) {δ : ℝ} (h : Small f δ)
    (e : J → W) (B : I → Finset W) (r : Finset W)
    (hd : Pairwise fun x y => Disjoint (B x) (B y)) (hr : ∀ x, Disjoint r (B x)) :
    Small (fun s => f (pullSet e (r ∪ s.biUnion B))) δ := by
  refine small_map f h _ (pullSet_union e) (pullSet_disj e) (fun s => s.biUnion B)
    (fun _ _ => union_biUnion) ?_ r ?_
  · intro s t hst
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨x,hx,hxz⟩ := mem_biUnion.mp hz
    obtain ⟨y,hy,hyz⟩ := mem_biUnion.mp hz'
    refine disjoint_left.mp (hd (show x ≠ y from ?_)) hxz hyz
    intro he
    subst y
    exact disjoint_left.mp hst hx hy
  · intro s
    refine disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨x,_,hxz⟩ := mem_biUnion.mp hz'
    exact disjoint_left.mp (hr x) hz hxz

lemma small_copies {R : ℕ} {f : Finset I → ℝ} {δ : ℝ} (h : Small f δ) :
    Small (fun s : Finset (Fin R × I) => ∑ i, f (sectionAt s i)) (R * δ) := by
  have t (i : Fin R) : Small (fun s => f (sectionAt s i)) δ := by
    intro s a b c sa sb sc ab ac bc
    let e := fun x : I => (i,x)
    have hd := pullSet_disj e
    have t' := h _ _ _ _ (hd _ _ sa) (hd _ _ sb) (hd _ _ sc) (hd _ _ ab) (hd _ _ ac) (hd _ _ bc)
    change |diff3 (fun u => f (pullSet e u)) s a b c| ≤ δ
    simpa only [diff3,pullSet_union] using t'
  simpa using small_sum univ (fun i s => f (sectionAt s i)) (fun _ : Fin R => δ) (fun i _ => t i)
end BlockEntropy
end

-- Transport colorings to the ordered integer blocks.
noncomputable section
namespace BlockEntropy
open Finset

def HC {n : ℕ} (a : Fin n → ℕ) : Prop :=
  ∀ A : Fin n → Finset ℤ,
    (∀ i, (A i).card = a i) →
    (∀ i j, i < j → ∀ x ∈ A i, ∀ y ∈ A j, x < y) →
    let U := Finset.univ.biUnion A
    ∃ color : Finset ℤ → Bool,
      ∀ (k : Fin n) (base : Finset ℤ) (B : {x : ℤ // x ∈ A k} → Finset ℤ),
        base ⊆ U → (∀ x, B x ⊆ U) →
        (∀ x, Disjoint base (B x)) → Pairwise (fun x y => Disjoint (B x) (B y)) →
        (∀ x, B x ∩ A k = {x.val} ∧ IsLeast (↑(B x) : Set ℤ) x.val) →
        ∃ I J : Finset {x : ℤ // x ∈ A k},
          color (base ∪ I.biUnion B) ≠ color (base ∪ J.biUnion B)

variable {I : Type}

lemma anchor_eq [Fintype I] (A : Finset ℤ) (e : I ≃ ↥A) (B : ↥A → Finset ℤ) (r : Finset ℤ)
    (hr : ∀ x, Disjoint r (B x)) (hb : ∀ x, B x ∩ A = {x.val}) (s : Finset I) :
    pullSet (fun j => (e j).val) (r ∪ s.biUnion (fun j => B (e j))) = s := by
  ext j
  have h : (e j).val ∈ B (e j) := (mem_inter.mp (show (e j).val ∈ B (e j) ∩ A by
    rw [hb]; simp)).1
  rw [mem_pullSet,mem_union,mem_biUnion]
  constructor
  · rintro (a|⟨k,hk,b⟩)
    · exact (disjoint_left.mp (hr _) a h).elim
    · have a := mem_inter.mpr (And.intro b (e j).property)
      rw [hb,mem_singleton] at a
      exact (e.injective (Subtype.ext a)).symm ▸ hk
  · exact fun hj => Or.inr ⟨j,hj,h⟩

lemma prior_eq {J : Type} [Fintype J] (e : J → ℤ) (B : I → Finset ℤ) (r : Finset ℤ)
    (hb : ∀ i j, e j ∉ B i) (s : Finset I) :
    pullSet e (r ∪ s.biUnion B) = pullSet e r := by
  ext j
  simp [mem_pullSet,hb]

lemma translate_biUnion {J : Type} (e : I ≃ J) (B : J → Finset ℤ) (s : Finset I) :
    (s.map e.toEmbedding).biUnion B = s.biUnion (fun j => B (e j)) := by
  ext z
  simp only [mem_biUnion,mem_map]
  constructor
  · rintro ⟨a,⟨b,hb,rfl⟩,ha⟩
    exact ⟨b,hb,ha⟩
  · rintro ⟨b,hb,ha⟩
    exact ⟨e b,⟨b,hb,rfl⟩,ha⟩

lemma block_equiv {A : Finset ℤ} (B : Stage) (h : A.card = B.size) :
    Nonempty (B.Idx ≃ ↥A) := by
  exact ⟨Fintype.equivOfCardEq (by simpa [Stage.size] using h.symm)⟩
end BlockEntropy
end

-- Telescoping quadratic approximation.
noncomputable section
namespace BlockEntropy
open Finset
variable {I : Type} [DecidableEq I]

def quad (c : ℝ) (l : I → ℝ) (b : I → I → ℝ) (s : Finset I) : ℝ :=
  c + ∑ i ∈ s, (l i + (∑ j ∈ s, b i j) / 2)

lemma quad_zero (c : ℝ) (l : I → ℝ) (b : I → I → ℝ) : Small (quad c l b) 0 := by
  intro s a d e sa sd se ad ae de
  have sad := disjoint_union_left.mpr ⟨sd,ad⟩
  have sae := disjoint_union_left.mpr ⟨se,ae⟩
  have sde := disjoint_union_left.mpr ⟨se,de⟩
  have sade := disjoint_union_left.mpr ⟨sae,de⟩
  unfold diff3 quad
  simp only [sum_union sade,sum_union sad,sum_union sae,sum_union sde,
    sum_union sa,sum_union sd,sum_union se,add_div,sum_add_distrib]
  exact le_of_eq (by ring_nf; simp)

def weight (f : Finset I → ℝ) (i j : I) : ℝ :=
  if i = j then 0 else f ({i} ∪ {j}) - f {i} - f {j} + f ∅

lemma weight_symm (f : Finset I → ℝ) (i j : I) : weight f i j = weight f j i := by
  unfold weight
  rw [union_comm]
  by_cases h : i = j
  · subst j; simp
  rw [if_neg h,if_neg (Ne.symm h)]; ring

lemma err_add {a b c x y : ℝ} (ha : |a| ≤ x) (hb : |b| ≤ y) (h : c = a+b) :
    |c| ≤ x+y := by rw [h]; exact (abs_add_le _ _).trans (add_le_add ha hb)

lemma step_error {f : Finset I → ℝ} {δ : ℝ} (h : Small f δ)
    (i : I) (s : Finset I) (hi : i ∉ s) :
    |f (s ∪ {i}) - f s - (f {i} - f ∅) - ∑ j ∈ s, weight f i j| ≤ (s.card : ℝ) * δ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [mem_insert,not_or] at hi
    have t := h ∅ s {i} {j} (by simp) (by simp) (by simp) (by simpa using hi.2)
      (by simpa using hj) (by simpa using hi.1)
    simp only [diff3,empty_union] at t
    rw [card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul,sum_insert hj]
    apply err_add (ih hi.2) t
    rw [weight,if_neg hi.1, insert_eq,union_comm {j} s, union_right_comm s {j} {i}]
    ring

def approx (f : Finset I → ℝ) : Finset I → ℝ :=
  quad (f ∅) (fun i => f {i} - f ∅) (weight f)

lemma approx_add (f : Finset I → ℝ) (i : I) (s : Finset I) (hi : i ∉ s) :
    approx f (insert i s) = approx f s + (f {i} - f ∅) + ∑ j ∈ s, weight f i j := by
  unfold approx quad
  simp only [sum_insert hi,add_div,sum_add_distrib]
  have a : weight f i i = 0 := by simp [weight]
  have b : (∑ j ∈ s, weight f j i / 2) = ∑ j ∈ s, weight f i j / 2 := by
    apply sum_congr rfl
    intro j _
    rw [weight_symm f j i]
  rw [a,b]
  simp only [div_eq_mul_inv,← sum_mul]
  ring

lemma approx_error {f : Finset I → ℝ} {δ : ℝ} (hd : 0 ≤ δ) (h : Small f δ)
    (s : Finset I) : |f s - approx f s| ≤ (s.card : ℝ) ^ 2 * δ := by
  induction s using Finset.induction_on with
  | empty => simp [approx,quad]
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,approx_add f i s hi]
    apply le_trans (b := (s.card : ℝ)^2 * δ + s.card * δ)
    · apply err_add ih (step_error h i s hi)
      rw [insert_eq,union_comm {i} s]
      ring
    · have hh : 0 ≤ (s.card : ℝ) * δ := by positivity
      linarith
end BlockEntropy
end

-- Lifting a small modular error to a real error.
noncomputable section
namespace BlockEntropy
open Finset
variable {I : Type} [DecidableEq I]

lemma small_mul {f : Finset I → ℝ} {δ a : ℝ} (h : Small f δ) (ha : 0 ≤ a) :
    Small (fun s => a * f s) (a*δ) := by
  intro s b c d sb sc sd bc bd cd
  have e := mul_le_mul_of_nonneg_left (h s b c d sb sc sd bc bd cd) ha
  rw [show diff3 (fun s => a * f s) s b c d = a * diff3 f s b c d by unfold diff3; ring,
    abs_mul,abs_of_nonneg ha]
  exact e

lemma small_add {f g : Finset I → ℝ} {δ ε : ℝ} (hf : Small f δ) (hg : Small g ε) :
    Small (fun s => f s + g s) (δ + ε) := by
  intro s a b c sa sb sc ab ac bc
  apply err_add (hf s a b c sa sb sc ab ac bc) (hg s a b c sa sb sc ab ac bc)
  unfold diff3; ring

lemma small_diff {f g : Finset I → ℝ} {δ ε : ℝ} (hf : Small f δ) (hg : Small g ε) :
    Small (fun s => f s - g s) (δ + ε) := by
  intro s a b c sa sb sc ab ac bc
  have e := hg s a b c sa sb sc ab ac bc
  rw [← abs_neg] at e
  apply err_add (hf s a b c sa sb sc ab ac bc) e
  unfold diff3; ring

lemma small_shift {f : Finset I → ℝ} {δ : ℝ} (h : Small f δ) (a : ℝ) :
    Small (fun s => f s - a) δ := by
  intro s b c d sb sc sd bc bd cd
  convert h s b c d sb sc sd bc bd cd using 2
  unfold diff3; ring

lemma small_abs {f : Finset I → ℝ} {δ : ℝ} (h : ∀ s, |f s| ≤ δ) : Small f (8*δ) := by
  intro s a b c _ _ _ _ _ _
  simp only [abs_le,diff3] at h ⊢
  constructor <;> linarith [h (s ∪ a ∪ b ∪ c),h (s ∪ a ∪ b),h (s ∪ a ∪ c),
    h (s ∪ b ∪ c),h (s ∪ a),h (s ∪ b),h (s ∪ c),h s]

lemma small_int {n : Finset I → ℤ} {δ : ℝ} (d : δ < 1)
    (h : Small (fun s => (n s : ℝ)) δ) : Small (fun s => (n s : ℝ)) 0 := by
  intro s a b c sa sb sc ab ac bc
  have e := (h s a b c sa sb sc ab ac bc).trans_lt d
  let z : ℤ := n (s ∪ a ∪ b ∪ c) - n (s ∪ a ∪ b) - n (s ∪ a ∪ c) - n (s ∪ b ∪ c) +
    n (s ∪ a) + n (s ∪ b) + n (s ∪ c) - n s
  have hz : diff3 (fun t => (n t : ℝ)) s a b c = (z : ℝ) := by
    simp [diff3,z]
  rw [hz] at e ⊢
  have he : |z| < 1 := by exact_mod_cast e
  have hne := abs_lt.mp he
  have hzero : z = 0 := by omega
  simp [hzero]

lemma lift_arc {f : Finset I → ℝ} {δ : ℝ} (h : Small f δ) (hd : δ ≤ 1/2)
    (harc : ∀ s, Arc (1/32) (f s)) :
    ∃ q : Finset I → ℝ, Small q 0 ∧ ∀ s, |f s - q s| ≤ 1/32 := by
  unfold Arc at harc
  choose n hn using harc
  refine ⟨fun s => n s, ?_, hn⟩
  have t := small_diff h (small_abs hn)
  simp only [sub_sub_cancel] at t
  exact small_int (by linarith : δ+8*(1/32) < 1) t
end BlockEntropy
end

-- The tail error cannot destroy the arc obstruction.
noncomputable section
namespace BlockEntropy
open Finset

def shade (x : ℝ) : Bool := decide (x - ⌊x⌋ ≤ (1/2:ℝ))

def center (b : Bool) : ℝ := if b then 1/4 else 3/4

lemma shade_arc (x : ℝ) : Arc (1/4) (x - center (shade x)) := by
  refine ⟨⌊x⌋,?_⟩
  have a := Int.floor_le x
  have b := Int.lt_floor_add_one x
  simp only [shade,center,decide_eq_true_eq,abs_le]
  split <;> constructor <;> linarith

lemma avoid (B : Stage) (h : Finset B.Idx → ℝ) {δ : ℝ}
    (hd : 0 ≤ δ) (hs : Small h δ) (hb : B.size^2 * δ ≤ (1/100:ℝ)) :
    ∃ s : Finset B.Idx, shade (B.val s + h s) ≠ shade (B.val ∅ + h ∅) := by
  by_contra! same
  let c := center (shade (B.val ∅ + h ∅))
  apply B.good _ (small_shift (quad_zero (h ∅) (fun i => h {i} - h ∅) (weight h)) c)
  intro s
  have hsize : (s.card : ℝ) ≤ B.size := by
    exact_mod_cast (card_le_univ s)
  have e := (approx_error hd hs s).trans ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) hsize 2) hd).trans hb)
  have v := shade_arc (B.val s + h s)
  rw [same s] at v
  obtain ⟨n,hn⟩ := v
  refine ⟨n,?_⟩
  change |B.val s + (approx h s - c) - n| ≤ 26/100
  change |B.val s + h s - c - n| ≤ 1/4 at hn
  rw [abs_le] at e hn ⊢
  constructor <;> linarith
end BlockEntropy
end

-- A local entropy bound on eight vertices.
noncomputable section
namespace BlockEntropy
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

def ent (x : ℝ) := x * Real.log x

lemma ent_err {x m : ℝ} (h : 0 ≤ x) (le : x ≤ m) :
    |ent x - x * Real.log m| ≤ m := by
  by_cases h0 : x = 0
  · simpa [ent,h0] using (h.trans le)
  have hx : 0 < x := lt_of_le_of_ne h (Ne.symm h0)
  have hm := hx.trans_le le
  rw [ent,abs_le]
  have t := Real.log_le_sub_one_of_pos (div_pos hm hx)
  rw [Real.log_div hm.ne' hx.ne'] at t
  have r := mul_le_mul_of_nonneg_right t h
  rw [sub_mul (m / x),div_mul_cancel₀ _ hx.ne'] at r
  have v := mul_le_mul_of_nonneg_left (Real.log_le_log hx le) h
  constructor <;> linarith

lemma eight_err {x y z t p q r u m : ℝ}
    (a : |x| ≤ m) (b : |y| ≤ m) (c : |z| ≤ m) (d : |t| ≤ m)
    (e : |p| ≤ m) (f : |q| ≤ m) (g : |r| ≤ m) (h : |u| ≤ m) :
    |x-y-z-t+p+q+r-u| ≤ 8*m := by
  simp only [abs_le] at *
  constructor <;> linarith

lemma ent8 (x y z t p q r u : ℝ)
    (h : x^2-y^2-z^2-t^2+p^2+q^2+r^2-u^2 = 0) :
    |ent (x^2)-ent (y^2)-ent (z^2)-ent (t^2)+ent (p^2)+ent (q^2)+ent (r^2)-ent (u^2)| ≤
      8*(x^2+y^2+z^2+t^2+p^2+q^2+r^2+u^2) := by
  let m := x^2+y^2+z^2+t^2+p^2+q^2+r^2+u^2
  have he := eight_err (m:=m)
    (ent_err (sq_nonneg x) (by unfold m; linarith [sq_nonneg y,sq_nonneg z,sq_nonneg t,sq_nonneg p,sq_nonneg q,sq_nonneg r,sq_nonneg u]))
    (ent_err (sq_nonneg y) (by unfold m; linarith [sq_nonneg x,sq_nonneg z,sq_nonneg t,sq_nonneg p,sq_nonneg q,sq_nonneg r,sq_nonneg u]))
    (ent_err (sq_nonneg z) (by unfold m; linarith [sq_nonneg x,sq_nonneg y,sq_nonneg t,sq_nonneg p,sq_nonneg q,sq_nonneg r,sq_nonneg u]))
    (ent_err (sq_nonneg t) (by unfold m; linarith [sq_nonneg x,sq_nonneg y,sq_nonneg z,sq_nonneg p,sq_nonneg q,sq_nonneg r,sq_nonneg u]))
    (ent_err (sq_nonneg p) (by unfold m; linarith [sq_nonneg x,sq_nonneg y,sq_nonneg z,sq_nonneg t,sq_nonneg q,sq_nonneg r,sq_nonneg u]))
    (ent_err (sq_nonneg q) (by unfold m; linarith [sq_nonneg x,sq_nonneg y,sq_nonneg z,sq_nonneg t,sq_nonneg p,sq_nonneg r,sq_nonneg u]))
    (ent_err (sq_nonneg r) (by unfold m; linarith [sq_nonneg x,sq_nonneg y,sq_nonneg z,sq_nonneg t,sq_nonneg p,sq_nonneg q,sq_nonneg u]))
    (ent_err (sq_nonneg u) (by unfold m; linarith [sq_nonneg x,sq_nonneg y,sq_nonneg z,sq_nonneg t,sq_nonneg p,sq_nonneg q,sq_nonneg r]))
  rw [abs_le] at he ⊢
  change -(8*m) ≤ _ ∧ _ ≤ 8*m
  have e := congrArg (fun a => a * Real.log m) h
  constructor <;> linarith

lemma sq8 {x y z t p q r u : ℝ} (a : x = p+q+r-2*u) (b : y = p+q-u)
    (c : z = p+r-u) (d : t = q+r-u) :
    x^2-y^2-z^2-t^2+p^2+q^2+r^2-u^2 = 0 := by
  rw [a,b,c,d]; ring
end BlockEntropy
end

-- Two orthogonal sign bases with constant absolute cross inner products.
noncomputable section
namespace BlockEntropy
open Finset

structure HP (J : Type) [Fintype J] [DecidableEq J] where
  H : J → J → ℝ
  K : J → J → ℝ
  hsign : ∀ i j, H i j = 1 ∨ H i j = -1
  ksign : ∀ i j, K i j = 1 ∨ K i j = -1
  hrow : ∀ i j, (∑ t, H i t * H j t) = if i = j then (Fintype.card J : ℝ) else 0
  hcol : ∀ i j, (∑ t, H t i * H t j) = if i = j then (Fintype.card J : ℝ) else 0
  kcol : ∀ i j, (∑ t, K t i * K t j) = if i = j then (Fintype.card J : ℝ) else 0
  cross : ∀ i j, (∑ t, H i t * K j t)^2 = (Fintype.card J : ℝ)

def baseH (i j : Fin 4) : ℤ := if i = j then -1 else 1
def baseK (i j : Fin 4) : ℤ := if j = 0 then -baseH i j else baseH i j

lemma small_orth (A : Fin 4 → Fin 4 → ℤ)
    (ha : ∀ i j, (∑ t, A i t * A j t) = if i = j then 4 else 0)
    (i j : Fin 4) : (∑ t, (A i t : ℝ) * A j t) = if i = j then (Fintype.card (Fin 4) : ℝ) else 0 := by
  have h := congrArg (fun x : ℤ => (x : ℝ)) (ha i j)
  simpa using h

def base : HP (Fin 4) where
  H := fun i j => baseH i j
  K := fun i j => baseK i j
  hsign := by intro i j; unfold baseH; split <;> simp
  ksign := by intro i j; unfold baseK baseH; split_ifs <;> simp
  hrow := small_orth baseH (by decide +kernel)
  hcol := small_orth (fun i j => baseH j i) (by decide +kernel)
  kcol := small_orth (fun i j => baseK j i) (by decide +kernel)
  cross := by
    have h : ∀ i j, (∑ t, baseH i t * baseK j t)^2 = 4 := by decide +kernel
    intro i j
    simpa using congrArg (fun x : ℤ => (x : ℝ)) (h i j)

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

def prodM (A : I → I → ℝ) (B : J → J → ℝ) (i j : I × J) := A i.1 j.1 * B i.2 j.2

omit [DecidableEq I] [DecidableEq J] in
lemma prod_dot (A C : I → I → ℝ) (B D : J → J → ℝ) (i j : I × J) :
    (∑ t, prodM A B i t * prodM C D j t) =
      (∑ s, A i.1 s * C j.1 s) * (∑ t, B i.2 t * D j.2 t) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro t _
  unfold prodM
  ring

lemma prod_orth (A : I → I → ℝ) (B : J → J → ℝ)
    (ha : ∀ i j, (∑ t, A i t * A j t) = if i = j then (Fintype.card I : ℝ) else 0)
    (hb : ∀ i j, (∑ t, B i t * B j t) = if i = j then (Fintype.card J : ℝ) else 0)
    (i j : I × J) :
    (∑ t, prodM A B i t * prodM A B j t) = if i = j then (Fintype.card (I × J) : ℝ) else 0 := by
  rw [prod_dot,ha,hb,Fintype.card_prod,Nat.cast_mul]
  by_cases a : i.1 = j.1 <;> by_cases b : i.2 = j.2 <;> simp [Prod.ext_iff,a,b]

lemma pm {x y : ℝ} (h : x = 1 ∨ x = -1) (k : y = 1 ∨ y = -1) :
    x*y = 1 ∨ x*y = -1 := by
  rcases h with rfl|rfl <;> rcases k with rfl|rfl <;> norm_num

def HP.prod (A : HP I) (B : HP J) : HP (I × J) where
  H := prodM A.H B.H
  K := prodM A.K B.K
  hsign := fun i j => pm (A.hsign i.1 j.1) (B.hsign i.2 j.2)
  ksign := fun i j => pm (A.ksign i.1 j.1) (B.ksign i.2 j.2)
  hrow := prod_orth _ _ A.hrow B.hrow
  hcol := prod_orth (fun i j => A.H j i) (fun i j => B.H j i) A.hcol B.hcol
  kcol := prod_orth (fun i j => A.K j i) (fun i j => B.K j i) A.kcol B.kcol
  cross := by
    intro i j
    rw [prod_dot,mul_pow,A.cross,B.cross,Fintype.card_prod,Nat.cast_mul]
end BlockEntropy
end

-- The entropy of squared coordinates in the first basis.
noncomputable section
namespace BlockEntropy
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

def sign (s : Finset I) (i : I) : ℝ := if i ∈ s then -1 else 1

def HP.coord (A : HP I) (s : Finset I) (i : I) : ℝ :=
  (∑ j, A.H i j * sign s j) / (Fintype.card I : ℝ)

def HP.cost (A : HP I) (s : Finset I) : ℝ := ∑ i, ent ((A.coord s i)^2)

omit [Fintype I] in
lemma sign_union {s t : Finset I} (h : Disjoint s t) (j : I) :
    sign (s ∪ t) j = sign s j + sign t j - sign ∅ j := by
  by_cases a : j ∈ s
  · have b := disjoint_left.mp h a
    simp [sign,a,b]
  by_cases b : j ∈ t <;> simp [sign,a,b]

lemma coord_union (A : HP I) {s t : Finset I} (h : Disjoint s t) (i : I) :
    A.coord (s ∪ t) i = A.coord s i + A.coord t i - A.coord ∅ i := by
  simp only [HP.coord,sign_union h,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,add_div,sub_div]

lemma hp_energy (A : HP I) [Nonempty I] (s : Finset I) : ∑ i, (A.coord s i)^2 = 1 := by
  have h : (Fintype.card I : ℝ) ≠ 0 := by positivity
  simp only [HP.coord, div_pow]
  simp only [div_eq_mul_inv, ← sum_mul]
  have e : ∀ i, (∑ j, A.H i j * sign s j)^2 =
      ∑ j, ∑ k, A.H i j * A.H i k * (sign s j * sign s k) := by
    intro i
    rw [sq,sum_mul]
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    apply sum_congr rfl
    intro k _
    ring
  simp only [e]
  rw [sum_comm]
  have v (j : I) : (∑ i, ∑ k, A.H i j * A.H i k * (sign s j * sign s k)) =
      (Fintype.card I : ℝ) := by
    rw [sum_comm]
    simp only [← sum_mul,A.hcol,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
    unfold sign
    split <;> simp
  simp only [v,sum_const,card_univ,nsmul_eq_mul,← sq]
  exact mul_inv_cancel₀ (pow_ne_zero 2 h)

lemma cost_small (A : HP I) [Nonempty I] : Small A.cost 64 := by
  intro s a b c sa sb sc ab ac bc
  have sab := disjoint_union_left.mpr ⟨sb,ab⟩
  have sac := disjoint_union_left.mpr ⟨sc,ac⟩
  have sbc := disjoint_union_left.mpr ⟨sc,bc⟩
  have sabc := disjoint_union_left.mpr ⟨sac,bc⟩
  have h (i : I) := ent8 (A.coord (s ∪ a ∪ b ∪ c) i) (A.coord (s ∪ a ∪ b) i)
      (A.coord (s ∪ a ∪ c) i) (A.coord (s ∪ b ∪ c) i) (A.coord (s ∪ a) i)
      (A.coord (s ∪ b) i) (A.coord (s ∪ c) i) (A.coord s i)
      (by apply sq8 <;> simp only [coord_union A sabc,coord_union A sab,coord_union A sac,
          coord_union A sbc,coord_union A sa,coord_union A sb,coord_union A sc] <;> ring)
  have k := sum_le_sum (s:=univ) fun i _ => h i
  simp only [← mul_sum,sum_add_distrib,hp_energy] at k
  simp only [diff3,HP.cost,← sum_sub_distrib,← sum_add_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  exact k.trans (by norm_num)
end BlockEntropy
end

-- Equal second moments after including both signs of every row.
noncomputable section
namespace BlockEntropy
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

def row (u : I → ℝ) : Finset I := univ.filter fun j => u j = -1

def moment (g : Finset I → ℝ) (A : I → I → ℝ) := ∑ i, (g (row (A i)) + g (row (A i))ᶜ)

omit [DecidableEq I] in
lemma sum_at_row (u F : I → ℝ) (h : ∀ i, u i = 1 ∨ u i = -1) :
    (∑ j ∈ row u, F j) = ∑ j, (1-u j)/2*F j := by
  rw [row,sum_filter]
  apply sum_congr rfl
  intro j _
  rcases h j with e|e <;> norm_num [e]

lemma sum_at_compl (u F : I → ℝ) (h : ∀ i, u i = 1 ∨ u i = -1) :
    (∑ j ∈ (row u)ᶜ, F j) = ∑ j, (1+u j)/2*F j := by
  have e : (row u)ᶜ = univ.filter fun j => u j ≠ -1 := by ext; simp [row]
  rw [e,sum_filter]
  apply sum_congr rfl
  intro j _
  rcases h j with e'|e' <;> norm_num [e']

lemma row_quad (u : I → ℝ) (h : ∀ i, u i = 1 ∨ u i = -1)
    (c : ℝ) (l : I → ℝ) (b : I → I → ℝ) :
    quad c l b (row u) + quad c l b (row u)ᶜ =
      (c+c) + ∑ i, (l i + ∑ j, (1+u i*u j)*b i j/4) := by
  unfold quad
  simp only [sum_at_row u _ h,sum_at_compl u _ h]
  rw [add_add_add_comm,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  simp only [mul_add,mul_sum,div_eq_mul_inv,sum_mul]
  rw [add_add_add_comm,← sum_add_distrib]
  congr 1
  · ring
  · apply sum_congr rfl
    intro j _
    ring

lemma moment_quad (A : HP I) (c : ℝ) (l : I → ℝ) (b : I → I → ℝ) :
    moment (quad c l b) A.H = moment (quad c l b) A.K := by
  unfold moment
  simp only [row_quad _ (A.hsign _), row_quad _ (A.ksign _), sum_add_distrib]
  congr 2
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv_lhs => rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib,A.hcol,A.kcol]

lemma moment_small (A : HP I) {g : Finset I → ℝ} (h : Small g 0) :
    moment g A.H = moment g A.K := by
  have e : g = approx g := by
    funext s
    have t := approx_error le_rfl h s
    simpa [sub_eq_zero] using t
  rw [e]
  exact moment_quad A _ _ _
end BlockEntropy
end

-- No uniform quadratic approximation of the entropy on sign vectors.
noncomputable section
namespace BlockEntropy
open Finset
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

omit [Nonempty I] in
lemma sign_row (u : I → ℝ) (h : ∀ j, u j = 1 ∨ u j = -1) (j : I) : sign (row u) j = u j := by
  rcases h j with e|e <;> norm_num [sign,row,e]

omit [Nonempty I] in
lemma cost_compl (A : HP I) (s : Finset I) : A.cost sᶜ = A.cost s := by
  have h (i : I) : sign sᶜ i = -sign s i := by
    by_cases a : i ∈ s <;> simp [sign,a]
  simp only [HP.cost,HP.coord,h,mul_neg,sum_neg_distrib,neg_div,neg_sq]

lemma cost_H (A : HP I) (i : I) : A.cost (row (A.H i)) = 0 := by
  have h : (Fintype.card I : ℝ) ≠ 0 := by positivity
  unfold HP.cost
  apply sum_eq_zero
  intro j _
  simp only [HP.coord,sign_row _ (A.hsign i),A.hrow]
  split <;> simp [h,ent]

lemma cost_K (A : HP I) (i : I) : A.cost (row (A.K i)) = -Real.log (Fintype.card I) := by
  have h : (Fintype.card I : ℝ) ≠ 0 := by positivity
  have e (j : I) : (A.coord (row (A.K i)) j)^2 = (Fintype.card I : ℝ)⁻¹ := by
    simp only [HP.coord,sign_row _ (A.ksign i),div_pow,A.cross]
    field_simp
  simp only [HP.cost,e,ent,Real.log_inv,sum_const,card_univ,nsmul_eq_mul]
  rw [← mul_assoc,mul_inv_cancel₀ h,one_mul]

lemma separate (A : HP I) {r : ℝ} (big : 1/16 < r * Real.log (Fintype.card I))
    (q : Finset I → ℝ) (hq : Small q 0)
    (close : ∀ s, |r*A.cost s - q s| ≤ 1/32) : False := by
  have hH (i : I) : -(1/16 : ℝ) ≤ q (row (A.H i)) + q (row (A.H i))ᶜ := by
    have a := abs_le.mp (close (row (A.H i)))
    have b := abs_le.mp (close (row (A.H i))ᶜ)
    rw [cost_compl] at b
    rw [cost_H] at a b
    linarith
  have hK (i : I) : q (row (A.K i)) + q (row (A.K i))ᶜ < -(1/16 : ℝ) := by
    have a := abs_le.mp (close (row (A.K i)))
    have b := abs_le.mp (close (row (A.K i))ᶜ)
    rw [cost_compl] at b
    rw [cost_K] at a b
    linarith
  have bad : moment q A.K < moment q A.H :=
    sum_lt_sum_of_nonempty univ_nonempty fun i _ => (hK i).trans_le (hH i)
  exact ne_of_lt bad (moment_small A hq).symm
end BlockEntropy
end

-- An arbitrarily small third-difference budget with a fixed arc obstruction.
noncomputable section
namespace BlockEntropy
open Finset
variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]

lemma bad_input (A : HP I) {a : ℝ} (ha : 0 < a) {L : ℕ} (_hL : 0 < L)
    (small : (L:ℝ) * (a*64) ≤ 1/2) (big : 1/16 < ((L:ℝ)*a) * Real.log (Fintype.card I))
    (Q : Finset I → ℝ) (hQ : Small Q 0) :
    ∃ x, ¬Arc (1/32) ((L:ℝ) * (a*A.cost x - a*A.cost ∅ + Q x - Q ∅)) := by
  by_contra! h
  have hf := small_shift (small_mul (cost_small A) ha.le) (a*A.cost ∅)
  have hsum := small_mul (small_shift (small_add hf hQ) (Q ∅)) (Nat.cast_nonneg (α:=ℝ) L)
  rw [add_zero] at hsum
  obtain ⟨q,hq,close⟩ := lift_arc hsum small h
  have hlow := small_mul (small_shift hQ (a*A.cost ∅ + Q ∅)) (Nat.cast_nonneg (α:=ℝ) L)
  have e := small_diff hq hlow
  rw [mul_zero,zero_add] at e
  apply separate A big _ e
  intro s
  convert close s using 2
  ring

def Repeats (L R : ℕ) :=
  ∀ {J : Type} [Fintype J] [DecidableEq J] (f : Finset J → ℝ),
    (∀ Q : Finset J → ℝ, Small Q 0 → ∃ x, ¬Arc (1/32) ((L:ℝ)*(f x - f ∅ + Q x - Q ∅))) →
    ∀ P : Finset (Fin R × J) → ℝ, Small P 0 → ¬ ∀ S, Arc (26/100) ((∑ i, f (sectionAt S i)) + P S)

lemma large_HP (n : ℕ) : ∃ J : Type, ∃ ft : Fintype J, ∃ de : DecidableEq J,
    Nonempty (@HP J ft de) ∧ n < @Fintype.card J ft := by
  induction n with
  | zero => exact ⟨Fin 4,_,_,⟨base⟩,by simp⟩
  | succ n ih =>
    obtain ⟨J,ft,de,⟨A⟩,h⟩ := ih
    let _ := ft
    let _ := de
    exact ⟨J × Fin 4, inferInstance, inferInstance, ⟨A.prod base⟩, by
      rw [Fintype.card_prod,Fintype.card_fin]
      omega⟩

lemma supply {L R : ℕ} (hL : 0 < L) (hR : 0 < R) (rep : Repeats L R) : Supply := by
  intro δ hδ
  let a := min ((1/2)/((L:ℝ)*64)) (δ/((R:ℝ)*64))
  have ha : 0 < a := lt_min (by positivity) (by positivity)
  have h1 : (L:ℝ)*(a*64) ≤ 1/2 := by
    rw [show (L:ℝ)*(a*64) = a*(L*64) by ring,← le_div_iff₀ (by positivity : 0 < (L:ℝ)*64)]
    exact min_le_left _ _
  have h2 : (R:ℝ)*(a*64) ≤ δ := by
    rw [show (R:ℝ)*(a*64) = a*(R*64) by ring,← le_div_iff₀ (by positivity : 0 < (R:ℝ)*64)]
    exact min_le_right _ _
  obtain ⟨n,hn⟩ := exists_nat_gt (Real.exp ((1/16) / ((L:ℝ) * a)))
  obtain ⟨J,ft,de,⟨A⟩,hj⟩ := large_HP n
  let _ := ft
  let _ := de
  let _ : Nonempty J := Fintype.card_pos_iff.mp (Nat.zero_lt_of_lt hj)
  let _ : NeZero R := ⟨hR.ne'⟩
  have big : 1/16 < ((L:ℝ)*a) * Real.log (Fintype.card J) := by
    rw [mul_comm,← div_lt_iff₀ (by positivity : 0 < (L:ℝ)*a),← Real.exp_lt_exp,Real.exp_log (by positivity)]
    exact hn.trans (by exact_mod_cast hj)
  let f := fun s => a * A.cost s
  have g := @rep J ft de f (bad_input A ha hL h1 big)
  refine ⟨{ Idx := Fin R × J, val := fun s => ∑ i, f (sectionAt s i), good := g },?_⟩
  intro s b c d sb sc sd bc bd cd
  exact (small_copies (R:=R) (small_mul (cost_small A) ha.le) s b c d sb sc sd bc bd cd).trans h2
end BlockEntropy
end

-- Conclude the coloring argument.
noncomputable section
namespace BlockEntropy
open Finset

theorem solve (rep : ∃ L R : ℕ, 0 < L ∧ 0 < R ∧ Repeats L R) :
    ∃ a : ℕ → ℕ, (∀ i, 0 < a i) ∧ ∀ m : ℕ, HC (fun i : Fin (m + 1) => a i.val) := by
  classical
  obtain ⟨L,R,hL,hR,hrep⟩ := rep
  obtain ⟨b,u,hu,hdec,hbound,hsmall⟩ := stages (supply hL hR hrep)
  refine ⟨fun i => (b i).size,fun i => (b i).pos,?_⟩
  intro m A card ord
  let T := Fin (m+1)
  have ex (i : T) := block_equiv (b i.val) (card i)
  let e := fun i : T => Classical.choice (ex i)
  let p := fun (i : T) (x : (b i.val).Idx) => (e i x).val
  let v := fun (i : T) (s : Finset ℤ) => (b i.val).val (pullSet (p i) s)
  let col := fun s => shade (∑ i : T, v i s)
  refine ⟨col,?_⟩
  intro k r B _ _ hr hd hB
  let W := (b k.val).Idx
  let C := fun x : W => B (e k x)
  let U := fun s : Finset W => r ∪ s.biUnion C
  let f := fun (i : T) (s : Finset W) => v i (U s)
  let tail := fun s => ∑ i ∈ univ.erase k, f i s
  let δ := fun i : T => if k < i then u i.val / 2 else 0
  have hs (i : T) (hi : i ∈ univ.erase k) : Small (f i) (δ i) := by
    have hik : i ≠ k := (mem_erase.mp hi).1
    by_cases hki : k < i
    · have eδ : δ i = u i.val/2 := if_pos hki
      rw [eδ]
      apply small_pull _ (hsmall _) (p i) C r _ (fun x => hr _)
      exact fun x y ne => hd (fun h => ne ((e k).injective h))
    · have lt := lt_of_le_of_ne (le_of_not_gt hki) hik
      have miss (x : W) (y : (b i.val).Idx) : p i y ∉ C x := by
        intro hy
        have h1 := ord i k lt _ (e i y).property _ (e k x).property
        exact (not_le_of_gt h1) ((hB (e k x)).2.2 hy)
      have he (s : Finset W) : f i s = v i r := by
        unfold f v U
        rw [prior_eq _ _ _ miss]
      intro s a d t _ _ _ _ _ _
      simp only [diff3,he,δ,if_neg hki]
      exact le_of_eq (by ring_nf; simp)
  have ht := small_sum (univ.erase k) f δ hs
  have eqsum : (∑ i ∈ univ.erase k, δ i) = ∑ i, δ i := by
    have a := sum_erase_add univ δ (mem_univ k)
    rw [show δ k = 0 from if_neg (lt_irrefl _),add_zero] at a
    exact a
  rw [eqsum] at ht
  have ht' : Small tail (u (k.val+1)) := by
    intro s a d t sa sd st ad at' dt
    exact (ht s a d t sa sd st ad at' dt).trans (telescope u hu hdec k)
  have eval (s : Finset W) : col (U s) = shade ((b k.val).val s + tail s) := by
    have ek : f k s = (b k.val).val s := by
      change (b k.val).val (pullSet (fun j => (e k j).val) (r ∪ s.biUnion (fun j => B (e k j)))) = _
      rw [anchor_eq _ _ _ _ hr (fun x => (hB x).1)]
    change shade (∑ i, f i s) = _
    rw [← add_sum_erase _ (fun i => f i s) (mem_univ k),ek]
  obtain ⟨s,hne⟩ := avoid (b k.val) tail (hu _).le ht' (hbound _)
  refine ⟨s.map (e k).toEmbedding,(∅ : Finset W).map (e k).toEmbedding,?_⟩
  rw [translate_biUnion,translate_biUnion]
  change col (U s) ≠ col (U ∅)
  rwa [eval,eval]
end BlockEntropy
end

theorem OMA.solution : type_of% @OMA.S_mo_293622.main :=
  BlockEntropy.solve BlockEntropy.repetition
