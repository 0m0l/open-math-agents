import OMAStatements.S_oeis_a215594

namespace OMA.S_oeis_a215594
open Finset
abbrev hit (k j : ℕ) : Prop := j = low k ∨ j = high k

/-- Replacing both arguments of f by their negatives changes the common
coefficient by (−1)^k. The term k=0 contributes once. -/
def weight (signed : Bool) (j : ℕ) : ℚ :=
  if ∃ k ∈ range (j+1), hit k j then
    if signed ∧ ∃ k ∈ range (j+1), hit k j ∧ k%2=1 then -1 else 1
  else 0

noncomputable def theta (signed : Bool) (n : ℕ) : ℝ :=
  ∑' j:ℕ, (weight signed j:ℝ)*(1/(n:ℝ))^j

/-- Somos's generating function f(−x,−x⁴)/f(x,x⁴) at x=1/n. -/
noncomputable def value (n : ℕ) : ℝ := theta true n / theta false n

def General : Prop := ∀ i:ℕ, ∀ b:Fin 2,
  EventualQP fun m=>(complete (value (2*m+b.val)) i).map Int.floor

end OMA.S_oeis_a215594


/-!
The period, one-sided floor and analytic evaluation lemmas below are
adapted from the project's A098151 proof, PR #65713 (submitted by
Robert Leshner, with OpenAI Codex). The period argument originated in
the A247112 proof, PR #54883. The theta support and gap proof are specific
to Somos's A215594.
-/
namespace A215594Period
open Polynomial Filter

-- The period and one-sided floor lemmas are from the A247112 proof in PR #54883.
lemma power_jump (D t r i : ℕ) : ∃ a : ℤ,
    ((D*t+r:ℕ):ℤ)^i=(r:ℤ)^i+(D:ℤ)*a := by
  induction i with
  | zero => exact ⟨0,by simp⟩
  | succ i ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨(t:ℤ)*(r:ℤ)^i+k*((D*t+r:ℕ):ℤ),?_⟩
    rw [pow_succ,pow_succ,hk]; push_cast; ring

lemma period (P : Polynomial ℚ) : ∃ D : ℕ, 0 < D ∧ ∀ r t : ℕ, ∃ z : ℤ,
    P.eval ((D*t+r:ℕ):ℚ)=P.eval (r:ℚ)+(z:ℚ) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨D,hD,p1⟩ := hp; obtain ⟨K,hK,q1⟩ := hq
    refine ⟨D*K,by positivity,?_⟩; intro r t
    obtain ⟨v,hv⟩ := p1 r (K*t); obtain ⟨w,hw⟩ := q1 r (D*t)
    rw [←Nat.mul_assoc] at hv; rw [←Nat.mul_assoc,Nat.mul_comm K D] at hw
    exact ⟨v+w,by rw [eval_add,eval_add,hv,hw]; push_cast;ring⟩
  | monomial i c =>
    refine ⟨c.den,c.den_pos,?_⟩; intro r t
    obtain ⟨z,hz⟩ := power_jump c.den t r i
    have hq : ((c.den*t+r:ℕ):ℚ)^i = (r:ℚ)^i+(c.den:ℚ)*(z:ℚ) := by exact_mod_cast hz
    refine ⟨c.num*z,?_⟩
    rw [eval_monomial,eval_monomial,hq]
    push_cast
    have hh : (c.num:ℚ)/(c.den:ℚ)=c := c.num_div_den
    have hc : c*(c.den:ℚ) = (c.num:ℚ) := ((eq_div_iff (by exact_mod_cast c.den_nz : (c.den:ℚ)≠0)).mp hh.symm)
    linear_combination (z:ℚ)*hc

lemma floor_side (q : ℚ) (e : ℕ → ℝ) (he : Tendsto e atTop (nhds 0))
    (hs : (∀ᶠ n in atTop, 0 < e n) ∨ (∀ᶠ n in atTop, e n < 0)) :
    ∃ z : ℤ, 0 ≤ q-(z:ℚ) ∧ q-(z:ℚ) ≤ 1 ∧ ∀ᶠ n in atTop, ⌊(q:ℝ)+e n⌋ = z := by
  rcases hs with hp|hm
  · let z := ⌊q⌋
    have h1 : (z:ℚ) ≤ q := Int.floor_le _
    have h2 : q < (z:ℚ)+1 := Int.lt_floor_add_one _
    refine ⟨z,by linarith,by linarith,?_⟩
    have hr1 : (z:ℝ) ≤ (q:ℝ) := by exact_mod_cast h1
    have hr2 : (q:ℝ) < (z:ℝ)+1 := by exact_mod_cast h2
    filter_upwards [hp,he.eventually_lt_const (by linarith : 0 < (z:ℝ)+1-(q:ℝ))] with n hp hsmall
    exact Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
  · let z := ⌈q⌉-1
    have h1 : (z:ℚ) < q := by dsimp [z]; push_cast; linarith [Int.ceil_lt_add_one q]
    have h2 : q ≤ (z:ℚ)+1 := by dsimp [z]; push_cast; simpa using Int.le_ceil q
    refine ⟨z,by linarith,by linarith,?_⟩
    have hr1 : (z:ℝ) < (q:ℝ) := by exact_mod_cast h1
    have hr2 : (q:ℝ) ≤ (z:ℝ)+1 := by exact_mod_cast h2
    filter_upwards [hm,he.eventually_const_lt (by linarith : (z:ℝ)-(q:ℝ)<0)] with n hm hsmall
    exact Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩


theorem fract_period (P : Polynomial ℚ) : ∃ D : ℕ, 0 < D ∧ ∀ i j : ℕ,
    i % D = j % D → Int.fract (P.eval (i:ℚ)) = Int.fract (P.eval (j:ℚ)) := by
  obtain ⟨D,hD,h⟩ := period P
  refine ⟨D,hD,?_⟩
  have reduce (i : ℕ) : Int.fract (P.eval (i:ℚ)) = Int.fract (P.eval ((i % D:ℕ):ℚ)) := by
    obtain ⟨z,hz⟩ := h (i%D) (i/D)
    rw [Nat.div_add_mod] at hz
    rw [hz,Int.fract_add_intCast]
  intro i j hij
  rw [reduce i,reduce j,hij]
end A215594Period

namespace OMA.S_oeis_a215594
open Filter Finset
abbrev Seq := ℕ → ℝ
def Bounded (a:ℕ→ℚ) := ∃ C:ℝ, 0≤C ∧ ∀ j, |(a j:ℝ)|≤C
noncomputable def ev (a:ℕ→ℚ) (n:ℕ) : ℝ := ∑' j:ℕ, (a j:ℝ)*(1/(n:ℝ))^j
noncomputable def val (p:Polynomial ℚ) (x:ℚ) : ℝ := (p.eval x:ℚ)

lemma weight_bound (s : Bool) : Bounded (weight s) := by
  refine ⟨1,by norm_num,fun j=>?_⟩
  unfold weight
  split_ifs <;> norm_num

lemma summ {a:ℕ→ℚ} (h:Bounded a) {n:ℕ} (hn:2≤n) :
    Summable (fun j:ℕ=>(a j:ℝ)*(1/(n:ℝ))^j) := by
  obtain ⟨C,hC,ha⟩:=h
  have hx : |1/(n:ℝ)|<1 := by rw [abs_of_nonneg (by positivity)];exact (div_lt_one (by positivity)).2 (by exact_mod_cast (show 1<n by omega))
  apply Summable.of_norm_bounded ((summable_geometric_of_abs_lt_one hx).mul_left C)
  intro j
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : 0≤(1/(n:ℝ))^j)]
  exact mul_le_mul_of_nonneg_right (ha j) (by positivity)

lemma ev_add {a b:ℕ→ℚ} (ha:Bounded a) (hb:Bounded b) {n:ℕ} (hn:2≤n) :
    ev (fun j=>a j+b j) n=ev a n+ev b n := by
  unfold ev
  rw [←(summ ha hn).tsum_add (summ hb hn)]
  apply tsum_congr
  intro j;push_cast;ring

def shift (i:ℕ) (a:ℕ→ℚ) (j:ℕ) := if i≤j then a (j-i) else 0
noncomputable def polyMix (p:Polynomial ℚ) (a:ℕ→ℚ) (j:ℕ) : ℚ :=
  ∑ i ∈ p.support, p.coeff i*shift i a j

lemma shiftBound {a:ℕ→ℚ} {C:ℝ} (hc:0≤C) (ha:∀ j,|(a j:ℝ)|≤C) (i j:ℕ) :
    |(shift i a j:ℝ)|≤C := by unfold shift;split_ifs <;> simp_all

lemma polyBound {a:ℕ→ℚ} (h:Bounded a) (p:Polynomial ℚ) : Bounded (polyMix p a) := by
  obtain ⟨C,hC,ha⟩:=h
  refine ⟨∑ i ∈ p.support, |(p.coeff i:ℝ)| *C,by positivity,fun j=>?_⟩
  unfold polyMix
  push_cast
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (shiftBound hC ha i j) (abs_nonneg _)

lemma shiftSum {a:ℕ→ℚ} (h:Bounded a) (i:ℕ) {n:ℕ} (hn:2≤n) :
    HasSum (fun j:ℕ=>(shift i a j:ℝ)*(1/(n:ℝ))^j) ((1/(n:ℝ))^i*ev a n) := by
  rw [←hasSum_nat_add_iff' i]
  have e : (∑ j ∈ range i,(shift i a j:ℝ)*(1/(n:ℝ))^j)=0 := by
    apply sum_eq_zero;intro j hj
    simp [shift,not_le.mpr (mem_range.mp hj)]
  rw [e,sub_zero]
  have e' : (fun j:ℕ=>(shift i a (j+i):ℝ)*(1/(n:ℝ))^(j+i)) =
      (fun j:ℕ=>(1/(n:ℝ))^i*((a j:ℝ)*(1/(n:ℝ))^j)) := by
    funext j;simp [shift,pow_add];ring
  rw [e']
  exact (summ h hn).hasSum.mul_left _

lemma polyEval {a:ℕ→ℚ} (h:Bounded a) (p:Polynomial ℚ) {n:ℕ} (hn:2≤n) :
    ev (polyMix p a) n=val p (1/n)*ev a n := by
  have s (i:ℕ) (_:i∈p.support) := (shiftSum h i hn).mul_left (p.coeff i:ℝ)
  have e:=hasSum_sum s
  have v : val p (1/n)*ev a n = ∑ i ∈ p.support,(p.coeff i:ℝ)*((1/(n:ℝ))^i*ev a n) := by
    rw [val,Polynomial.eval_eq_sum,Polynomial.sum]
    push_cast
    rw [Finset.sum_mul]
    apply sum_congr rfl;intro i _;ring
  rw [v,←e.tsum_eq]
  apply tsum_congr
  intro j
  unfold polyMix
  push_cast
  rw [Finset.sum_mul]
  apply sum_congr rfl; intro i _;ring

lemma addBound {a b:ℕ→ℚ} (ha:Bounded a) (hb:Bounded b) : Bounded (fun j=>a j+b j) := by
  obtain ⟨C,hC,h⟩:=ha;obtain ⟨D,hD,g⟩:=hb
  exact ⟨C+D,add_nonneg hC hD,fun j=>by push_cast;exact (abs_add_le _ _).trans (add_le_add (h j) (g j))⟩

lemma evTail {a:ℕ→ℚ} {C:ℝ} (hc:0≤C) (hb:∀ j, |(a j:ℝ)|≤C) {n:ℕ} (hn:2≤n) :
    |ev a n|≤2*C := by
  have h:=summ (a:=a) ⟨C,hc,hb⟩ hn
  have nr : (2:ℝ)≤n := by exact_mod_cast hn
  have hx : 0≤1/(n:ℝ) := by positivity
  have hy : 1/(n:ℝ)≤1/2 := by gcongr
  have hs:=summable_geometric_of_abs_lt_one (show |1/(n:ℝ)|<1 by rw [abs_of_nonneg hx];linarith)
  calc |ev a n| = ‖∑'j,(a j:ℝ)*(1/(n:ℝ))^j‖ := (Real.norm_eq_abs _).symm
       _ ≤ ∑' j, ‖(a j:ℝ)*(1/(n:ℝ))^j‖ := norm_tsum_le_tsum_norm h.norm
       _ ≤ ∑' j, C*(1/(n:ℝ))^j := h.norm.tsum_le_tsum (fun j=>by
          rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (pow_nonneg hx j)]
          exact mul_le_mul_of_nonneg_right (hb j) (pow_nonneg hx j)) (hs.mul_left C)
       _ = C*(1-1/(n:ℝ))⁻¹ := by rw [tsum_mul_left,tsum_geometric_of_lt_one hx (by linarith)]
       _ ≤ 2*C := by
         rw [←div_eq_mul_inv]
         apply (div_le_iff₀ (by linarith)).2
         nlinarith [mul_nonneg hc (sub_nonneg.mpr hy)]

lemma leading {a:ℕ→ℚ} (hb:Bounded a) (k:ℕ) (hz:∀ j<k,a j=0) :
    Tendsto (fun n:ℕ=>ev a n*(n:ℝ)^k) atTop (nhds (a k:ℝ)) := by
  obtain ⟨C,hC,ha⟩:=hb
  have hlim : Tendsto (fun n:ℕ=>2*C/(n:ℝ)) atTop (nhds 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _=>norm_nonneg _) _ hlim
  filter_upwards [eventually_ge_atTop 2] with n hn
  have pos:0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  let b:=fun j:ℕ=>a (j+(k+1))
  have he:= (summ (a:=a) ⟨C,hC,ha⟩ hn).sum_add_tsum_nat_add (k+1)
  have pre : (∑j ∈ range (k+1),(a j:ℝ)*(1/(n:ℝ))^j)=(a k:ℝ)*(1/(n:ℝ))^k := by
    rw [sum_range_succ]
    rw [show (∑j ∈ range k,(a j:ℝ)*(1/(n:ℝ))^j)=0 by
      apply sum_eq_zero;intro j hj;simp [hz j (mem_range.mp hj)],zero_add]
  have rem : (∑'j:ℕ,(a (j+(k+1)):ℝ)*(1/(n:ℝ))^(j+(k+1))) =
      ev b n*(1/(n:ℝ))^(k+1) := by
    rw [ev,←tsum_mul_right]
    apply tsum_congr;intro j;rw [pow_add];ring
  rw [pre,rem] at he
  have eq : ev a n*(n:ℝ)^k-(a k:ℝ)=ev b n/n := by
    change _=ev a n at he
    rw [←he,pow_succ,div_pow,one_pow]
    field_simp;ring
  rw [eq,Real.norm_eq_abs,abs_div,abs_of_pos pos]
  exact div_le_div_of_nonneg_right (evTail hC (fun j=>ha (j+(k+1))) hn) pos.le
end OMA.S_oeis_a215594

namespace OMA.S_oeis_a215594
open Finset Polynomial

lemma low_step (k:ℕ) : low (k+1) = high k + 2*k+1 := by
  simp only [low,high,Nat.choose_succ_succ,Nat.choose_one_right]
  ring
lemma low_high (k:ℕ) : low k ≤ high k := by simp [high]
lemma low_mono : Monotone low := monotone_nat_of_le_succ (fun k => by
  rw [low_step];have := low_high k;omega)
lemma high_mono : Monotone high := fun a b h => by
  have := low_mono h
  dsimp [high];omega
lemma low_ge (k : ℕ) : k≤low k := by simp [low]

/-- Besides the term high k, every support point is at most low k or at
least low (k+1). Both separating gaps increase without bound. -/
lemma separate {k l j : ℕ} (hj : hit l j) :
    j≤low k ∨ (l=k ∧ j=high k) ∨ low (k+1)≤j := by
  rcases lt_trichotomy l k with lt|rfl|gt
  · left
    have h := low_mono (show l+1≤k by omega)
    rw [low_step] at h
    rcases hj with rfl|rfl <;> have := low_high l <;> omega
  · rcases hj with rfl|rfl
    · exact Or.inl le_rfl
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  · right;right
    have h := low_mono (show k+1≤l by omega)
    rcases hj with rfl|rfl
    · exact h
    · exact h.trans (low_high l)

lemma weight_high (s:Bool) {k:ℕ} (hk:0<k) :
    weight s (high k) = if s ∧ k%2=1 then -1 else 1 := by
  have mem : k ∈ range (high k+1) := mem_range.mpr (by have := (low_ge k).trans (low_high k);omega)
  have hitk : hit k (high k) := Or.inr rfl
  have unique (l:ℕ) (h: hit l (high k)) : l=k := by
    rcases separate (k:=k) h with a|a|a
    · dsimp [high] at a;omega
    · exact a.1
    · rw [low_step] at a;omega
  have eqv : (∃l∈range (high k+1),hit l (high k) ∧ l%2=1) ↔ k%2=1 := by
    constructor
    · rintro ⟨l,_,h,p⟩;rwa [unique l h] at p
    · intro p;exact ⟨k,mem,hitk,p⟩
  simp only [weight,if_pos (show ∃l∈range (high k+1),hit l (high k) from ⟨k,mem,hitk⟩),eqv]

lemma supported {s:Bool} {n:ℕ} (h:weight s n≠0) : ∃k,hit k n := by
  unfold weight at h
  split_ifs at h with e _ <;> try contradiction
  all_goals obtain ⟨k,_,hk⟩ := e;exact ⟨k,hk⟩

lemma mix_high (p:Polynomial ℚ) (s:Bool) {k i D:ℕ} (dp:p.natDegree≤D)
    (di:i≤D) (kd:D<k) : polyMix p (weight s) (high k+i) = p.coeff i * weight s (high k) := by
  unfold polyMix
  rw [Finset.sum_eq_single i]
  · rw [shift,if_pos (by omega),Nat.add_sub_cancel]
  · intro u hu hui
    have du := (le_natDegree_of_mem_supp u hu).trans dp
    have e : shift u (weight s) (high k+i)=0 := by
      by_contra! nz
      unfold shift at nz
      split_ifs at nz with en
      · obtain ⟨l,hl⟩ := supported nz
        rcases separate (k:=k) hl with a|a|a
        · dsimp [high] at a en;omega
        · omega
        · rw [low_step] at a;omega
      · contradiction
    rw [e,mul_zero]
  · intro hn;simp [notMem_support_iff.mp hn]

theorem independent (p q:Polynomial ℚ) (nz:p≠0 ∨ q≠0) :
    ∃ j,polyMix p (weight true) j + polyMix q (weight false) j≠0 := by
  by_contra! allzero
  let D:=max p.natDegree q.natDegree
  have dp:p.natDegree≤D:=le_max_left _ _
  have dq:q.natDegree≤D:=le_max_right _ _
  have both (i:ℕ) : p.coeff i=0 ∧ q.coeff i=0 := by
    by_cases di : i≤D
    · let k:=2*(D+1)
      have kd : D<k := by dsimp [k];omega
      have ke : k%2=0 := by dsimp [k];omega
      have ko : (k+1)%2=1 := by omega
      have a := allzero (high k+i)
      have b := allzero (high (k+1)+i)
      rw [mix_high p true dp di kd,mix_high q false dq di kd,weight_high true (by omega),weight_high false (by omega)] at a
      rw [mix_high p true dp di (show D<k+1 by omega),mix_high q false dq di (show D<k+1 by omega),weight_high true (by omega),weight_high false (by omega)] at b
      norm_num [ke,ko] at a b
      constructor <;> linarith
    · exact ⟨coeff_eq_zero_of_natDegree_lt (by omega),coeff_eq_zero_of_natDegree_lt (by omega)⟩
  have pz : p=0 := Polynomial.ext (fun i=>by simpa using (both i).1)
  have qz : q=0 := Polynomial.ext (fun i=>by simpa using (both i).2)
  exact nz.elim (fun h=>h pz) (fun h=>h qz)
end OMA.S_oeis_a215594

namespace OMA.S_oeis_a215594
open Finset

theorem ordered_support {k l j h:ℕ} (kl:k<l) (a:hit k j) (b:hit l h) : j<h := by
  have d := low_mono (show k+1≤l by omega)
  rw [low_step] at d
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;>
    have := low_high k <;> have := low_high l <;> omega

theorem support_unique {k l j:ℕ} (a:hit k j) (b:hit l j) : k=l := by
  rcases lt_trichotomy k l with h|h|h
  · exact (lt_irrefl _ (ordered_support h a b)).elim
  · exact h
  · exact (lt_irrefl _ (ordered_support h b a)).elim

theorem exponent_injective : Function.Injective exponent := by
  intro z w eq
  cases z with
  | ofNat k =>
    cases w with
    | ofNat l =>
      change low k=low l at eq
      have kl := support_unique (k:=k) (l:=l) (Or.inl rfl) (Or.inl eq)
      simp [kl]
    | negSucc l =>
      change low k=high (l+1) at eq
      have kl := support_unique (k:=k) (l:=l+1) (Or.inl rfl) (Or.inr eq)
      rw [kl] at eq
      dsimp [high] at eq;omega
  | negSucc k =>
    cases w with
    | ofNat l =>
      change high (k+1)=low l at eq
      have kl := support_unique (k:=k+1) (l:=l) (Or.inr rfl) (Or.inl eq)
      rw [←kl] at eq
      dsimp [high] at eq;omega
    | negSucc l =>
      change high (k+1)=high (l+1) at eq
      have kl := support_unique (k:=k+1) (l:=l+1) (Or.inr rfl) (Or.inr eq)
      have eq' : k=l := by omega
      simp [eq']

theorem weight_at (s:Bool) {k j:ℕ} (h:hit k j) :
    weight s j = if s then (-1)^k else 1 := by
  have lj : k≤j := by rcases h with rfl|rfl;exact low_ge k;exact (low_ge k).trans (low_high k)
  have km : k∈range (j+1) := mem_range.mpr (by omega)
  have parity : (∃ l ∈ range (j+1),hit l j ∧ l%2=1) ↔ k%2=1 := by
    constructor
    · rintro ⟨l,_,hl,p⟩;rwa [support_unique hl h] at p
    · exact fun p=>⟨k,km,h,p⟩
  simp only [weight,if_pos (show ∃ l ∈ range (j+1),hit l j from ⟨k,km,h⟩),parity]
  cases s <;> simp [neg_one_pow_eq_ite,Nat.even_iff]
  split_ifs <;> simp_all

/-- Reindexing the sparse coefficients recovers the original bilateral theta sum. -/
theorem theta_bilateral (s:Bool) (n:ℕ) :
    theta s n = ∑' z:ℤ, (if s then (-1:ℝ)^z.natAbs else 1)*(1/(n:ℝ))^(exponent z) := by
  let f (j:ℕ) := (weight s j:ℝ)*(1/(n:ℝ))^j
  have inc : Function.support f ⊆ Set.range exponent := by
    intro j hj
    have nz : weight s j≠0 := by
      intro h;apply hj;simp [f,h]
    obtain ⟨k,h⟩ := supported nz
    rcases h with rfl|rfl
    · exact ⟨.ofNat k,rfl⟩
    · cases k with
      | zero => exact ⟨.ofNat 0,rfl⟩
      | succ k => exact ⟨.negSucc k,rfl⟩
  change (∑' j:ℕ,f j) = _
  rw [← exponent_injective.tsum_eq inc]
  apply tsum_congr
  intro z
  cases z with
  | ofNat k =>
    dsimp only [f,exponent]
    rw [weight_at s (k:=k) (Or.inl rfl)]
    split_ifs <;> push_cast <;> rfl
  | negSucc k =>
    dsimp only [f,exponent,Int.natAbs_negSucc]
    rw [weight_at s (k:=k+1) (Or.inr rfl)]
    split_ifs <;> push_cast <;> rfl
end OMA.S_oeis_a215594

namespace OMA.S_oeis_a215594
open Filter Polynomial
noncomputable def line (p q:Polynomial ℚ) (n:ℕ) : ℝ := val p n*theta true n+val q n*theta false n
def Shape (f:Seq) (z:ℤ) (c:ℚ) := Tendsto (fun n:ℕ=>f n/(n:ℝ)^z) atTop (nhds (c:ℝ))
def HasLead (f:Seq) := ∃ z:ℤ, ∃ c:ℚ, c≠0 ∧ Shape f z c

lemma reflected (p:Polynomial ℚ) (D n:ℕ) (hd:p.natDegree≤D) (hn:0<n) :
    val (reflect D p) (1/n)*(n:ℝ)^D=val p n := by
  have nz:(n:ℚ)≠0 := by exact_mod_cast hn.ne'
  let _ : Invertible (n:ℚ):=invertibleOfNonzero nz
  have h:=eval₂_reflect_mul_pow (RingHom.id ℚ) (n:ℚ) D p hd
  simp only [invOf_eq_inv,eval₂_id] at h
  unfold val
  simpa only [one_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast] using congrArg ((↑):ℚ→ℝ) h

lemma line_lead (p q:Polynomial ℚ) (nz:p≠0 ∨ q≠0) : HasLead (line p q) := by
  let D:=max p.natDegree q.natDegree
  let P:=reflect D p
  let Q:=reflect D q
  have nz':P≠0 ∨ Q≠0 := by simpa [P,Q,reflect_eq_zero_iff] using nz
  let a:=fun j=>polyMix P (weight true) j + polyMix Q (weight false) j
  have h:∃ k,a k≠0:=independent P Q nz'
  let k:=Nat.find h
  have z:∀j<k,a j=0:=fun j hj=>not_ne_iff.mp (Nat.find_min h hj)
  have bound:=addBound (polyBound (weight_bound true) P) (polyBound (weight_bound false) Q)
  have v:=leading (a:=a) bound k z
  refine ⟨(D:ℤ)-k,a k,Nat.find_spec h,v.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 2] with n hn
  have en:=ev_add (polyBound (weight_bound true) P) (polyBound (weight_bound false) Q) hn
  change ev a n=_ at en
  rw [polyEval (weight_bound true) P hn,polyEval (weight_bound false) Q hn] at en
  change ev a n=val P (1/n)*theta true n+val Q (1/n)*theta false n at en
  have r:=reflected p D n (le_max_left _ _) (by omega)
  have s:=reflected q D n (le_max_right _ _) (by omega)
  change val P _*_=val p _ at r
  change val Q _*_=val q _ at s
  have np:0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  rw [line,en,←r,←s,zpow_sub₀ np.ne',zpow_natCast,zpow_natCast]
  field_simp

structure Mob where
  a : Polynomial ℚ
  b : Polynomial ℚ
  c : Polynomial ℚ
  d : Polynomial ℚ
  reg : a*d-b*c≠0

noncomputable def quotient (M:Mob) (n:ℕ) := line M.a M.b n/line M.c M.d n
noncomputable def lower (M:Mob) (P:Polynomial ℚ) : Mob :=
  ⟨M.a-P*M.c,M.b-P*M.d,M.c,M.d,by
    convert M.reg using 1
    ring⟩
noncomputable def swap (M:Mob) : Mob :=
  ⟨M.c,M.d,M.a,M.b,by
    intro e
    apply M.reg
    linear_combination -e⟩
noncomputable def start : Mob := ⟨1,0,0,1,by simp⟩

lemma shape_sign {f:Seq} {z:ℤ} {c:ℚ} (hc:c≠0) (h:Shape f z c) :
    (∀ᶠ n in atTop, 0<f n) ∨ (∀ᶠ n in atTop, f n<0) := by
  have nz : (c:ℝ)≠0 := by exact_mod_cast hc
  rcases lt_or_gt_of_ne nz with neg|pos
  · right
    filter_upwards [h.eventually_lt_const neg,eventually_ge_atTop 1] with n hn hp
    have := (div_lt_iff₀ (show 0<(n:ℝ)^z by positivity)).mp hn
    simpa using this
  · left
    filter_upwards [h.eventually_const_lt pos,eventually_ge_atTop 1] with n hn hp
    have := (lt_div_iff₀ (show 0<(n:ℝ)^z by positivity)).mp hn
    simpa using this

lemma shape_ne {f:Seq} (hf:HasLead f) : ∀ᶠ n in atTop,f n≠0 := by
  obtain ⟨z,c,hc,h⟩:=hf
  rcases shape_sign hc h with e|e
  · exact e.mono fun _ q=>q.ne'
  · exact e.mono fun _ q=>q.ne

lemma den_lead (M:Mob) : HasLead (line M.c M.d) := by
  apply line_lead
  by_contra! e
  exact M.reg (by simp [e.1,e.2])

lemma mob_lead (M:Mob) : HasLead (quotient M) := by
  have top: M.a≠0 ∨ M.b≠0 := by by_contra! e;exact M.reg (by simp [e.1,e.2])
  obtain ⟨u,c,hc,h⟩:=line_lead M.a M.b top
  obtain ⟨v,d,hd,k⟩:=den_lead M
  have hd':(d:ℝ)≠0 := by exact_mod_cast hd
  refine ⟨u-v,c/d,div_ne_zero hc hd,?_⟩
  unfold Shape
  rw [Rat.cast_div]
  apply (h.div k hd').congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  change (line M.a M.b n/(n:ℝ)^u)/(line M.c M.d n/(n:ℝ)^v) = _
  rw [quotient,zpow_sub₀ (by positivity : (n:ℝ)≠0)]
  simp [div_eq_mul_inv,mul_comm,mul_left_comm,mul_assoc]

lemma lower_eq (M:Mob) (P:Polynomial ℚ) :
    ∀ᶠ n in atTop, quotient (lower M P) n=quotient M n-val P n := by
  filter_upwards [shape_ne (den_lead M)] with n hn
  have top : line (M.a-P*M.c) (M.b-P*M.d) n =
      line M.a M.b n-val P n*line M.c M.d n := by simp [line,val];ring
  change line (M.a-P*M.c) (M.b-P*M.d) n / line M.c M.d n = _
  rw [top,quotient];field_simp
lemma quotient_start (n:ℕ) : quotient start n=value n := by simp [quotient,start,line,val,value]
lemma quotient_swap (M:Mob) (n:ℕ) : quotient (swap M) n=(quotient M n)⁻¹ := by simp [quotient,swap]
end OMA.S_oeis_a215594

namespace OMA.S_oeis_a215594
open Polynomial Filter
lemma small_shape {f:Seq} {z:ℤ} {c:ℚ} (h:Shape f z c) (hn:z<0) :
    Tendsto f atTop (nhds 0) := by
  have v:=h.mul ((tendsto_zpow_atTop_zero (𝕜:=ℝ) hn).comp tendsto_natCast_atTop_atTop)
  rw [mul_zero] at v
  apply v.congr'
  filter_upwards [eventually_ge_atTop 1] with n hp
  change f n/(n:ℝ)^z*(n:ℝ)^z=f n
  exact div_mul_cancel₀ _ (by positivity)

lemma order_drop {f:Seq} {z u:ℤ} {c:ℚ} (hc:c≠0) (h:Shape f u c)
    (small:Tendsto (fun n:ℕ=>f n/(n:ℝ)^z) atTop (nhds 0)) : u<z := by
  by_contra! ne
  rcases eq_or_lt_of_le ne with rfl|lt
  · have e:=tendsto_nhds_unique h small
    exact hc (by exact_mod_cast e)
  · have a:=small.mul ((tendsto_zpow_atTop_zero (𝕜:=ℝ) (show z-u<0 by omega)).comp tendsto_natCast_atTop_atTop)
    rw [mul_zero] at a
    have eq : (fun n:ℕ=>f n/(n:ℝ)^u) =ᶠ[atTop] (fun n:ℕ=>f n/(n:ℝ)^z*(n:ℝ)^(z-u)) := by
      filter_upwards [eventually_ge_atTop 1] with n hp
      rw [zpow_sub₀ (by positivity : (n:ℝ)≠0)]
      field_simp
    have e:=tendsto_nhds_unique h (a.congr' eq.symm)
    exact hc (by exact_mod_cast e)

lemma polynomial_part (f:Seq) (hyp:∀P:Polynomial ℚ,HasLead (fun n=>f n-val P n)) :
    ∃ P:Polynomial ℚ, Tendsto (fun n=>f n-val P n) atTop (nhds 0) ∧
    ((∀ᶠ n in atTop, 0<f n-val P n) ∨ (∀ᶠ n in atTop, f n-val P n<0)) := by
  have go (j:ℕ) : ∀ (P:Polynomial ℚ) (z:ℤ) (c:ℚ), z<(j:ℤ) → c≠0 →
      Shape (fun n=>f n-val P n) z c →
      ∃ Q:Polynomial ℚ, Tendsto (fun n=>f n-val Q n) atTop (nhds 0) ∧
      ((∀ᶠ n in atTop, 0<f n-val Q n) ∨ (∀ᶠ n in atTop, f n-val Q n<0)) := by
    induction j with
    | zero =>
      intro P z c hz hc hs
      exact ⟨P,small_shape hs (by omega),shape_sign hc hs⟩
    | succ j ih =>
      intro P z c hz hc hs
      by_cases hn:z<0
      · exact ⟨P,small_shape hs hn,shape_sign hc hs⟩
      let Q:=P+monomial z.toNat c
      obtain ⟨v,d,hd,he⟩:=hyp Q
      have sm : Tendsto (fun n:ℕ=>(f n-val Q n)/(n:ℝ)^z) atTop (nhds 0) := by
        have h:=hs.sub (tendsto_const_nhds (x:=(c:ℝ)))
        rw [sub_self] at h
        apply h.congr'
        filter_upwards [eventually_ge_atTop 1] with n hp
        simp only [Q,val,eval_add,eval_monomial,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast]
        have ez:(n:ℝ)^z=(n:ℝ)^z.toNat := by rw [←zpow_natCast,Int.toNat_of_nonneg (by omega)]
        rw [ez]
        field_simp
        ring
      have less:=order_drop hd he sm
      exact ih Q v d (by omega) hd he
  obtain ⟨z,c,hc,hs⟩:=hyp 0
  exact go (z.toNat+1) 0 z c (by omega) hc hs

lemma mob_part (M:Mob) :
    ∃ P:Polynomial ℚ, Tendsto (fun n=>quotient M n-val P n) atTop (nhds 0) ∧
    ((∀ᶠ n in atTop, 0<quotient M n-val P n) ∨ (∀ᶠ n in atTop, quotient M n-val P n<0)) := by
  apply polynomial_part
  intro P
  obtain ⟨z,c,hc,hs⟩:=mob_lead (lower M P)
  exact ⟨z,c,hc,hs.congr' ((lower_eq M P).mono fun n h=>by simp only [h])⟩

lemma digit (M:Mob) :
    ∃ (D:ℕ) (hD:0<D) (Q:Fin D→Polynomial ℚ), ∀ᶠ n in atTop,
      let q:=Q ⟨n%D,Nat.mod_lt _ hD⟩
      ((⌊quotient M n⌋:ℤ):ℚ)=q.eval (n:ℚ) ∧ Int.fract (quotient M n)≠0 ∧
      (Int.fract (quotient M n))⁻¹ = quotient (swap (lower M q)) n := by
  obtain ⟨P,he,hs⟩:=mob_part M
  obtain ⟨D,hD,per⟩:=A215594Period.period P
  let e:=fun n:ℕ=>quotient M n-val P n
  have side (r:Fin D) := A215594Period.floor_side (P.eval (r.val:ℚ)) e he hs
  choose z _ _ floor using side
  let Q:=fun r:Fin D=>P-C (P.eval (r.val:ℚ))+C (z r:ℚ)
  refine ⟨D,hD,Q,?_⟩
  have all' : ∀ᶠ n:ℕ in atTop, ∀r:Fin D,
      ⌊val P r.val+e n⌋=z r ∧ quotient (lower M (Q r)) n=quotient M n-val (Q r) n ∧
      quotient (lower M (Q r)) n≠0 :=
    eventually_all.mpr fun r=>(floor r).and ((lower_eq M (Q r)).and (shape_ne (mob_lead _)))
  filter_upwards [all'] with n hn
  let r:Fin D:=⟨n%D,Nat.mod_lt _ hD⟩
  obtain ⟨h1,h2,h3⟩:=hn r
  obtain ⟨v,hv⟩:=per r.val (n/D)
  change P.eval (((D*(n/D)+n%D):ℕ):ℚ)=_ at hv
  rw [Nat.div_add_mod] at hv
  have vr : val P n=val P r.val+v := by unfold val;exact_mod_cast hv
  have eq : quotient M n=(val P r.val+e n)+v := by dsimp [e];linarith
  have ff : ⌊quotient M n⌋=z r+v := by rw [eq,Int.floor_add_intCast,h1]
  have pq : ((⌊quotient M n⌋:ℤ):ℚ)=(Q r).eval (n:ℚ) := by
    simp only [Q,eval_add,eval_sub,eval_C,hv,ff,Int.cast_add]
    ring
  have pa : (⌊quotient M n⌋:ℝ)=val (Q r) n := by unfold val;exact_mod_cast pq
  have er : Int.fract (quotient M n)=quotient (lower M (Q r)) n := by
    rw [Int.fract,pa,h2]
  exact ⟨pq,er ▸ h3,by rw [quotient_swap,er]⟩
end OMA.S_oeis_a215594

namespace OMA.S_oeis_a215594
open Polynomial Filter
def residue {D:ℕ} (h:0<D) (n:ℕ) : Fin D := ⟨n%D,Nat.mod_lt _ h⟩

def Built (i:ℕ) : Prop := ∃ (D:ℕ) (hD:0<D) (M:Fin D→Mob), ∀ᶠ n in atTop,
  complete (value n) i=some (quotient (M (residue hD n)) n)

lemma advance (i:ℕ) (h:Built i) : Built (i+1) ∧
    EventualQP (fun n=>(complete (value n) i).map Int.floor) := by
  classical
  obtain ⟨D,hd,M,hit⟩:=h
  choose F hf Q dq using fun r:Fin D=>digit (M r)
  let K:=D * ∏r:Fin D, F r
  have hp:0<K := Nat.mul_pos hd (Finset.prod_pos fun r _=>hf r)
  have dd:D∣K := dvd_mul_right _ _
  have fd (r:Fin D) : F r∣K := dvd_trans (Finset.dvd_prod_of_mem F (Finset.mem_univ r)) (dvd_mul_left _ _)
  let R := fun j:ℕ => residue hd j
  let poly := fun j:ℕ => Q (R j) (residue (hf (R j)) j)
  let mx := fun j:ℕ => swap (lower (M (R j)) (poly j))
  have red (n:ℕ) : R (n%K)=R n := Fin.ext (Nat.mod_mod_of_dvd _ dd)
  have redF (n:ℕ) (r:Fin D) : residue (hf r) (n%K)=residue (hf r) n :=
    Fin.ext (Nat.mod_mod_of_dvd _ (fd r))
  have pick (n:ℕ) : poly (n%K)=poly n := by
    have same (u v:Fin D) (e:u=v) :
        Q u (residue (hf u) (n%K))=Q v (residue (hf v) n) := by
      subst v;rw [redF]
    exact same _ _ (red n)
  have good : ∀ᶠ n in atTop,
      complete (value n) (i+1)=some (quotient (mx (n%K)) n) ∧
      ∃z:ℤ,(complete (value n) i).map Int.floor=some z ∧ (z:ℚ)=(poly (n%K)).eval (n:ℚ) := by
    filter_upwards [hit,eventually_all.mpr dq] with n occ ev
    obtain ⟨fq,ne,nxt⟩:=ev (R n)
    change ((⌊quotient (M (R n)) n⌋:ℤ):ℚ)=(poly n).eval (n:ℚ) at fq
    change _=quotient (mx n) n at nxt
    change complete (value n) i=some (quotient (M (R n)) n) at occ
    have mxred : mx (n%K)=mx n := by simp only [mx,red,pick]
    rw [mxred,pick]
    exact ⟨by simp [complete,occ,ne,nxt],⌊quotient (M (R n)) n⌋,by simp [occ],fq⟩
  refine ⟨⟨K,hp,fun r=>mx r.val,good.mono fun n e=>e.1⟩,K,hp,fun r=>poly r.val,?_⟩
  exact eventually_atTop.mp (good.mono fun n e=>e.2)

lemma built (i:ℕ) : Built i := by
  induction i with
  | zero => exact ⟨1,by decide,fun _=>start,Eventually.of_forall fun n=>by simp [complete,quotient_start]⟩
  | succ i ih => exact (advance i ih).1

lemma parity_comp {f:ℕ→Option ℤ} (h:EventualQP f) (b:ℕ) : EventualQP (fun n=>f (2*n+b)) := by
  obtain ⟨D,hd,P,N,H⟩:=h
  let S:Polynomial ℚ := 2*X+C (b:ℚ)
  let r:=fun n:ℕ=>residue hd (2*n+b)
  have eq (m:ℕ) : r (m%D)=r m := by
    apply Fin.ext
    change (2*(m%D)+b)%D=(2*m+b)%D
    rw [Nat.add_mod,Nat.mul_mod, Nat.mod_mod,←Nat.mul_mod,←Nat.add_mod]
  refine ⟨D,hd,fun u=>(P (r u.val)).comp S,N,?_⟩
  intro m hm
  obtain ⟨z,fz,pz⟩:=H (2*m+b) (by omega)
  refine ⟨z,fz,?_⟩
  change (z:ℚ)=((P (r (m%D))).comp S).eval (m:ℚ)
  rw [eq,eval_comp]
  simpa [S,r,residue] using pz

theorem general : General := fun i b=>parity_comp (advance i (built i)).2 b.val
end OMA.S_oeis_a215594

namespace OMA.S_oeis_a215594
open Finset
lemma scaled_tail (a:ℕ→ℚ) (hb:∀j,|(a j:ℝ)|≤2) (L n:ℕ) (hn:2≤n) :
    |ev a n*(n:ℝ)^L-∑j ∈ range L, (a j:ℝ)*(n:ℝ)^(L-j)|≤4 := by
  have h:=summ (a:=a) ⟨2,by norm_num,hb⟩ hn
  have e:=h.sum_add_tsum_nat_add L
  let b:=fun j:ℕ=>a (j+L)
  have np:0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have tail : (∑'j:ℕ,(a (j+L):ℝ)*(1/(n:ℝ))^(j+L)) =
      ev b n*(1/(n:ℝ))^L := by
    rw [ev,←tsum_mul_right]
    apply tsum_congr;intro j;rw [pow_add];ring
  rw [tail] at e
  change _=ev a n at e
  have pre : (∑j ∈ range L,(a j:ℝ)*(1/(n:ℝ))^j)*(n:ℝ)^L=
      ∑j ∈ range L,(a j:ℝ)*(n:ℝ)^(L-j) := by
    rw [sum_mul]
    apply sum_congr rfl;intro j hj
    have p:(n:ℝ)^L=(n:ℝ)^(L-j)*(n:ℝ)^j := by rw [←pow_add,Nat.sub_add_cancel (mem_range.mp hj).le]
    rw [p,div_pow,one_pow]
    field_simp
  rw [←e,add_mul,pre,add_sub_cancel_left,div_pow,one_pow]
  have t:=evTail (a:=b) (by norm_num : (0:ℝ)≤2) (fun j=>hb (j+L)) hn
  rw [show ev b n*(1/(n:ℝ)^L)*(n:ℝ)^L=ev b n by field_simp]
  linarith only [t]


def truncatedCoeff (s:Bool) (j:ℕ) : ℚ :=
  match j with
  | 0 | 7 | 13 => 1
  | 1 | 4 | 18 | 27 => if s then -1 else 1
  | _ => 0

lemma truncated_table : ∀ (s:Bool) (j:Fin 29), weight s j = truncatedCoeff s j := by
  decide +kernel

def approximation (s:Bool) (x:ℝ) : ℝ :=
  x^29+x^22+x^16+(if s then (-1:ℝ) else 1)*(x^28+x^25+x^11+x^2)

/-- The two theta values at 1/n, after multiplication by n²⁹. -/
lemma theta_bounds (s:Bool) (n:ℕ) (hn : 2 ≤ n) :
    |theta s n*(n:ℝ)^29 - approximation s n|≤4 := by
  have hb (j:ℕ) : |(weight s j:ℝ)|≤2 := by
    unfold weight;split_ifs <;> norm_num
  have tail := scaled_tail (weight s) hb 29 n hn
  have replace : ∑ j ∈ range 29, (weight s j:ℝ)*(n:ℝ)^(29-j) =
      ∑ j ∈ range 29, (truncatedCoeff s j:ℝ)*(n:ℝ)^(29-j) := by
    apply sum_congr rfl
    intro j hj
    rw [show weight s j = truncatedCoeff s j from truncated_table s ⟨j,mem_range.mp hj⟩]
  rw [replace] at tail
  change |ev (weight s) n*(n:ℝ)^29-_|≤4
  convert tail using 2
  cases s <;> norm_num [approximation,Finset.sum_range_succ,truncatedCoeff] <;> ring
end OMA.S_oeis_a215594

namespace OMA.S_oeis_a215594

/-- Two terminal inequalities certify all partial quotients in the prefix.
The successive remainders satisfy rᵢ = aᵢ rᵢ₊₁ + rᵢ₊₂. -/
theorem endpoint_digits {f : ℝ} (a : ℕ → ℤ) (r : ℕ → ℝ) (N : ℕ)
    (start : f=r 0/r 1) (step : ∀ i ≤ N, r i = (a i:ℝ)*r (i+1) + r (i+2))
    (digits : ∀ i ≤ N, 0 < i → 1 ≤ a i)
    (last : 0 < r (N+2)) (ord : r (N+2) < r (N+1)) :
    ∀ i ≤ N, (complete f i).map Int.floor=some (a i) := by
  let Good (i:ℕ) := 0 < r (i+2) ∧ r (i+2) < r (i+1)
  have back : ∀ K ≤ N, Good K → ∀ j ≤ K, Good j := by
    intro K
    induction K with
    | zero =>
      intro _ h j hj;have : j=0 := by omega
      simpa [this] using h
    | succ K ih =>
      intro kn next j hj
      rcases hj.lt_or_eq with hj|rfl
      · have down : Good K := by
          obtain ⟨lp,up⟩ := next
          have step' := step (K+1) kn
          have di : (1:ℝ)  ≤  a (K+1) := by exact_mod_cast digits (K+1) kn (by omega)
          have rp : 0 < r (K+2) := lt_trans lp up
          exact ⟨rp,by nlinarith [mul_nonneg (sub_nonneg.mpr di) rp.le]⟩
        exact ih (by omega) down j (by omega)
      · exact next
  have allGood := back N le_rfl ⟨last,ord⟩
  have forward (i:ℕ) (hi:i ≤ N) : complete f i=some (r i/r (i+1)) := by
    induction i with
    | zero => simp [complete,start]
    | succ i ih =>
      have h := ih (by omega)
      have g := allGood i (by omega)
      obtain ⟨bp,bs⟩ := g
      have cp : 0 < r (i+1) := bp.trans bs
      have fr : 0 < r (i+2)/r (i+1) := div_pos bp cp
      have fl : r (i+2)/r (i+1) < 1 := (div_lt_one cp).mpr bs
      have eq : r i / r (i+1)=(a i:ℝ)+r (i+2)/r (i+1) := by rw [step i (by omega)];field_simp
      have d : ⌊r i/r (i+1)⌋=a i := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
      have part : Int.fract (r i/r (i+1))=r (i+2)/r (i+1) := by rw [Int.fract,d,eq];ring
      simp [complete,h,part,fr.ne']
  intro i hi
  obtain ⟨bp,bs⟩ := allGood i hi
  have cp := bp.trans bs
  have eq : r i/r (i+1)=(a i:ℝ)+r (i+2)/r (i+1) := by rw [step i hi];field_simp
  have fp := div_pos bp cp
  have lt := (div_lt_one cp).mpr bs
  rw [forward i hi]
  simp only [Option.map_some,Option.some.injEq]
  exact Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
end OMA.S_oeis_a215594

namespace OMA.S_oeis_a215594
def baseDigit (t:ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => (1*t+1)
  | 3 => 2
  | 4 => ((2*t+8)*t+7)
  | 5 => 1
  | 6 => 1
  | 7 => (1*t+1)
  | 8 => (4*t+10)
  | 9 => (1*t+1)
  | 10 => 2
  | 11 => ((2*t+10)*t+12)
  | 12 => (((16*t+80)*t+140)*t+82)
  | _ => 0
noncomputable def baseRem (t y z:ℝ) : ℕ → ℝ
  | 0 => 1*y+0*z
  | 1 => 0*y+1*z
  | 2 => 1*y+0*z
  | 3 => (-1)*y+1*z
  | 4 => (1*t+2)*y+(-(1*t+1))*z
  | 5 => (-(2*t+5))*y+(2*t+3)*z
  | 6 => (((4*t+26)*t+55)*t+37)*y+(-(((4*t+22)*t+39)*t+22))*z
  | 7 => (-(((4*t+26)*t+57)*t+42))*y+(((4*t+22)*t+41)*t+25)*z
  | 8 => (((8*t+52)*t+112)*t+79)*y+(-(((8*t+44)*t+80)*t+47))*z
  | 9 => (-((((8*t+64)*t+190)*t+248)*t+121))*y+((((8*t+56)*t+146)*t+168)*t+72)*z
  | 10 => (((((32*t+336)*t+1408)*t+2944)*t+3076)*t+1289)*y+(-(((((32*t+304)*t+1152)*t+2176)*t+2048)*t+767))*z
  | 11 => (-((((((32*t+368)*t+1752)*t+4416)*t+6210)*t+4613)*t+1410))*y+((((((32*t+336)*t+1464)*t+3384)*t+4370)*t+2983)*t+839)*z
  | 12 => ((((((64*t+768)*t+3840)*t+10240)*t+15364)*t+12302)*t+4109)*y+(-((((((64*t+704)*t+3232)*t+7920)*t+10916)*t+8014)*t+2445))*z
  | 13 => (-((((((((128*t+2176)*t+16160)*t+68464)*t+180960)*t+305540)*t+321816)*t+193327)*t+50718))*y+((((((((128*t+2048)*t+14304)*t+56944)*t+141280)*t+223612)*t+220392)*t+123601)*t+30179)*z
  | 14 => (((((((((((2048*t+45056)*t+450560)*t+2703360)*t+10813312)*t+30275584)*t+60541472)*t+86456672)*t+86396408)*t+57527496)*t+22965636)*t+4162985)*y+(-(((((((((((2048*t+43008)*t+410624)*t+2352640)*t+8986496)*t+24025344)*t+45864544)*t+62502848)*t+59569928)*t+37801520)*t+14368356)*t+2477123))*z
  | _ => 0
set_option maxHeartbeats 2200000 in
lemma baseEnd0 (t y z:ℝ) (ht:0≤t)
    (hy:|y-(approximation true (2*((1*t+2))))|≤4) (hz:|z-(approximation false (2*((1*t+2))))|≤4) :
    0 < (((((((((((2048*t+45056)*t+450560)*t+2703360)*t+10813312)*t+30275584)*t+60541472)*t+86456672)*t+86396408)*t+57527496)*t+22965636)*t+4162985)*y+(-(((((((((((2048*t+43008)*t+410624)*t+2352640)*t+8986496)*t+24025344)*t+45864544)*t+62502848)*t+59569928)*t+37801520)*t+14368356)*t+2477123))*z := by
  rw [abs_le] at hy hz
  have lbY : (((((((((((2048*t+45056)*t+450560)*t+2703360)*t+10813312)*t+30275584)*t+60541472)*t+86456672)*t+86396408)*t+57527496)*t+22965636)*t+4162985)*((approximation true (2*((1*t+2))))-4) ≤ (((((((((((2048*t+45056)*t+450560)*t+2703360)*t+10813312)*t+30275584)*t+60541472)*t+86456672)*t+86396408)*t+57527496)*t+22965636)*t+4162985)*y := by
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ (((((((((((2048*t+45056)*t+450560)*t+2703360)*t+10813312)*t+30275584)*t+60541472)*t+86456672)*t+86396408)*t+57527496)*t+22965636)*t+4162985) from by positivity)
    linarith only [hy]
  have lbZ : (-(((((((((((2048*t+43008)*t+410624)*t+2352640)*t+8986496)*t+24025344)*t+45864544)*t+62502848)*t+59569928)*t+37801520)*t+14368356)*t+2477123))*((approximation false (2*((1*t+2))))+4) ≤ (-(((((((((((2048*t+43008)*t+410624)*t+2352640)*t+8986496)*t+24025344)*t+45864544)*t+62502848)*t+59569928)*t+37801520)*t+14368356)*t+2477123))*z := by
    apply mul_le_mul_of_nonpos_left _ (show (-(((((((((((2048*t+43008)*t+410624)*t+2352640)*t+8986496)*t+24025344)*t+45864544)*t+62502848)*t+59569928)*t+37801520)*t+14368356)*t+2477123)) ≤ 0 from neg_nonpos.mpr (by positivity))
    linarith only [hz]
  have identity : (((((((((((2048*t+45056)*t+450560)*t+2703360)*t+10813312)*t+30275584)*t+60541472)*t+86456672)*t+86396408)*t+57527496)*t+22965636)*t+4162985)*((approximation true (2*((1*t+2))))-4)+(-(((((((((((2048*t+43008)*t+410624)*t+2352640)*t+8986496)*t+24025344)*t+45864544)*t+62502848)*t+59569928)*t+37801520)*t+14368356)*t+2477123))*((approximation false (2*((1*t+2))))+4)=(((((((((((((((((524288*t+17956864)*t+289341440)*t+2913075200)*t+20524564480)*t+107395670016)*t+432158855168)*t+1366008989696)*t+3433754907648)*t+6903451472896)*t+11100566454784)*t+14194871033728)*t+14258510974976)*t+11014491762080)*t+6319017704672)*t+2536998952560)*t+636438016800)*t+75113011600) := by
    unfold approximation;norm_num only [Bool.false_eq_true,ite_true,ite_false,reduceCtorEq];ring
  calc 0 < (((((((((((((((((524288*t+17956864)*t+289341440)*t+2913075200)*t+20524564480)*t+107395670016)*t+432158855168)*t+1366008989696)*t+3433754907648)*t+6903451472896)*t+11100566454784)*t+14194871033728)*t+14258510974976)*t+11014491762080)*t+6319017704672)*t+2536998952560)*t+636438016800)*t+75113011600) := by positivity
       _ = (((((((((((2048*t+45056)*t+450560)*t+2703360)*t+10813312)*t+30275584)*t+60541472)*t+86456672)*t+86396408)*t+57527496)*t+22965636)*t+4162985)*((approximation true (2*((1*t+2))))-4)+(-(((((((((((2048*t+43008)*t+410624)*t+2352640)*t+8986496)*t+24025344)*t+45864544)*t+62502848)*t+59569928)*t+37801520)*t+14368356)*t+2477123))*((approximation false (2*((1*t+2))))+4) := identity.symm
       _ ≤ _ := add_le_add lbY lbZ
set_option maxHeartbeats 2200000 in
lemma baseEnd1 (t y z:ℝ) (ht:0≤t)
    (hy:|y-(approximation true (2*((1*t+2))))|≤4) (hz:|z-(approximation false (2*((1*t+2))))|≤4) :
    0 < (-(((((((((((2048*t+45056)*t+450560)*t+2703488)*t+10815488)*t+30291744)*t+60609936)*t+86637632)*t+86701948)*t+57849312)*t+23158963)*t+4213703))*y+(((((((((((2048*t+43008)*t+410624)*t+2352768)*t+8988544)*t+24039648)*t+45921488)*t+62644128)*t+59793540)*t+38021912)*t+14491957)*t+2507302)*z := by
  rw [abs_le] at hy hz
  have lbY : (-(((((((((((2048*t+45056)*t+450560)*t+2703488)*t+10815488)*t+30291744)*t+60609936)*t+86637632)*t+86701948)*t+57849312)*t+23158963)*t+4213703))*((approximation true (2*((1*t+2))))+4) ≤ (-(((((((((((2048*t+45056)*t+450560)*t+2703488)*t+10815488)*t+30291744)*t+60609936)*t+86637632)*t+86701948)*t+57849312)*t+23158963)*t+4213703))*y := by
    apply mul_le_mul_of_nonpos_left _ (show (-(((((((((((2048*t+45056)*t+450560)*t+2703488)*t+10815488)*t+30291744)*t+60609936)*t+86637632)*t+86701948)*t+57849312)*t+23158963)*t+4213703)) ≤ 0 from neg_nonpos.mpr (by positivity))
    linarith only [hy]
  have lbZ : (((((((((((2048*t+43008)*t+410624)*t+2352768)*t+8988544)*t+24039648)*t+45921488)*t+62644128)*t+59793540)*t+38021912)*t+14491957)*t+2507302)*((approximation false (2*((1*t+2))))-4) ≤ (((((((((((2048*t+43008)*t+410624)*t+2352768)*t+8988544)*t+24039648)*t+45921488)*t+62644128)*t+59793540)*t+38021912)*t+14491957)*t+2507302)*z := by
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ (((((((((((2048*t+43008)*t+410624)*t+2352768)*t+8988544)*t+24039648)*t+45921488)*t+62644128)*t+59793540)*t+38021912)*t+14491957)*t+2507302) from by positivity)
    linarith only [hz]
  have identity : (-(((((((((((2048*t+45056)*t+450560)*t+2703488)*t+10815488)*t+30291744)*t+60609936)*t+86637632)*t+86701948)*t+57849312)*t+23158963)*t+4213703))*((approximation true (2*((1*t+2))))+4)+(((((((((((2048*t+43008)*t+410624)*t+2352768)*t+8988544)*t+24039648)*t+45921488)*t+62644128)*t+59793540)*t+38021912)*t+14491957)*t+2507302)*((approximation false (2*((1*t+2))))-4)=((((((((((((((((((262144*t+9043968)*t+146931712)*t+1493237760)*t+10634526720)*t+56340250624)*t+230010920960)*t+739494770688)*t+1896823319552)*t+3907612851712)*t+6474126142464)*t+8594933277568)*t+9059828921728)*t+7462504209024)*t+4682523038304)*t+2149592872736)*t+674943525332)*t+127795656112)*t+10738378524) := by
    unfold approximation;norm_num only [Bool.false_eq_true,ite_true,ite_false,reduceCtorEq];ring
  calc 0 < ((((((((((((((((((262144*t+9043968)*t+146931712)*t+1493237760)*t+10634526720)*t+56340250624)*t+230010920960)*t+739494770688)*t+1896823319552)*t+3907612851712)*t+6474126142464)*t+8594933277568)*t+9059828921728)*t+7462504209024)*t+4682523038304)*t+2149592872736)*t+674943525332)*t+127795656112)*t+10738378524) := by positivity
       _ = (-(((((((((((2048*t+45056)*t+450560)*t+2703488)*t+10815488)*t+30291744)*t+60609936)*t+86637632)*t+86701948)*t+57849312)*t+23158963)*t+4213703))*((approximation true (2*((1*t+2))))+4)+(((((((((((2048*t+43008)*t+410624)*t+2352768)*t+8988544)*t+24039648)*t+45921488)*t+62644128)*t+59793540)*t+38021912)*t+14491957)*t+2507302)*((approximation false (2*((1*t+2))))-4) := identity.symm
       _ ≤ _ := add_le_add lbY lbZ
set_option maxHeartbeats 2200000 in
lemma basePath (t:ℕ) : ∀ i≤12,
    (complete (value (2*(t+2))) i).map Int.floor=some (baseDigit t i) := by
  let n:ℕ:=2*(t+2)
  let y:=theta true n*(n:ℝ)^29
  let z:=theta false n*(n:ℝ)^29
  have nn : 2≤n := by dsimp [n];omega
  have ht : 0≤(t:ℝ) := Nat.cast_nonneg t
  have hy:=theta_bounds true n nn
  have hz:=theta_bounds false n nn
  have cast : (n:ℝ)=2*((1*(t:ℝ)+2)) := by dsimp [n];push_cast;ring
  change |y-approximation true (n:ℝ)|≤4 at hy
  change |z-approximation false (n:ℝ)|≤4 at hz
  rw [cast] at hy hz
  apply endpoint_digits (baseDigit t) (baseRem t y z) 12
  · simp only [baseRem,one_mul,zero_mul,add_zero,zero_add]
    change theta true n / theta false n = y/z
    dsimp only [y,z];rw [mul_div_mul_right _ _ (by positivity : (n:ℝ)^29≠0)]
  · intro i hi;interval_cases i <;> change _ = _ <;> norm_num [baseRem,baseDigit] <;> push_cast <;> ring
  · intro i hi ip;interval_cases i <;> norm_num [baseDigit] <;> rw [← sub_nonneg] <;> ring_nf <;> positivity
  · convert baseEnd0 (t:ℝ) y z ht hy hz using 1 <;> simp only [baseRem] <;> ring
  · apply sub_pos.mp
    convert baseEnd1 (t:ℝ) y z ht hy hz using 1 <;> simp only [baseRem] <;> ring
end OMA.S_oeis_a215594

namespace OMA.S_oeis_a215594
def oddDigit (t:ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => (2*t+4)
  | 3 => 2
  | 4 => ((8*t+40)*t+49)
  | 5 => 1
  | 6 => 1
  | 7 => (2*t+4)
  | 8 => (8*t+22)
  | 9 => (2*t+4)
  | 10 => 2
  | 11 => ((8*t+44)*t+60)
  | 12 => (((128*t+896)*t+2104)*t+1654)
  | 13 => (1*t+2)
  | 14 => 1
  | 15 => 1
  | 16 => 1
  | _ => 0
noncomputable def oddRem (t y z:ℝ) : ℕ → ℝ
  | 0 => 1*y+0*z
  | 1 => 0*y+1*z
  | 2 => 1*y+0*z
  | 3 => (-1)*y+1*z
  | 4 => (2*t+5)*y+(-(2*t+4))*z
  | 5 => (-(4*t+11))*y+(4*t+9)*z
  | 6 => (((32*t+248)*t+638)*t+544)*y+(-(((32*t+232)*t+558)*t+445))*z
  | 7 => (-(((32*t+248)*t+642)*t+555))*y+(((32*t+232)*t+562)*t+454)*z
  | 8 => (((64*t+496)*t+1280)*t+1099)*y+(-(((64*t+464)*t+1120)*t+899))*z
  | 9 => (-((((128*t+1280)*t+4792)*t+7960)*t+4951))*y+((((128*t+1216)*t+4328)*t+6840)*t+4050)*z
  | 10 => (((((1024*t+13056)*t+66560)*t+169600)*t+216008)*t+110021)*y+(-(((((1024*t+12544)*t+61440)*t+150400)*t+184000)*t+89999))*z
  | 11 => (-((((((2048*t+30208)*t+185472)*t+606720)*t+1115208)*t+1092034)*t+445035))*y+((((((2048*t+29184)*t+173184)*t+547776)*t+973928)*t+922838)*t+364046)*z
  | 12 => ((((((4096*t+61440)*t+384000)*t+1280000)*t+2400016)*t+2400076)*t+1000091)*y+(-((((((4096*t+59392)*t+358912)*t+1156992)*t+2098256)*t+2029676)*t+818091))*z
  | 13 => (-((((((((32768*t+671744)*t+6023168)*t+30852608)*t+98745600)*t+202208032)*t+258720240)*t+189100598)*t+60450495))*y+((((((((32768*t+655360)*t+5732352)*t+28640768)*t+89401600)*t+178527968)*t+222719760)*t+158699402)*t+49449506)*z
  | 14 => (((((((((((4194304*t+115343360)*t+1441792000)*t+10813440000)*t+54067183616)*t+189234896896)*t+473085604864)*t+844789517312)*t+1055972549056)*t+879956978688)*t+439962630648)*t+99986118821)*y+(-(((((((((((4194304*t+113246208)*t+1389887488)*t+10235281408)*t+50250366976)*t+172696903680)*t+423942044672)*t+743363878400)*t+912412992064)*t+746590880480)*t+366532601208)*t+81790301015))*z
  | 15 => (-((((((((((((4194304*t+123731968)*t+1672478720)*t+13697024000)*t+75694096384)*t+297369935872)*t+851561421824)*t+1790991579648)*t+2745650329280)*t+2992104284832)*t+2200135308264)*t+980100480715)*t+200032688137))*y+((((((((((((4194304*t+121634816)*t+1616379904)*t+13015056384)*t+70720962560)*t+273198292992)*t+769341584384)*t+1591276608512)*t+2399230150464)*t+2571595392576)*t+1859937081928)*t+815014202833)*t+163630051536)*z
  | 16 => ((((((((((((4194304*t+127926272)*t+1787822080)*t+15138816000)*t+86507536384)*t+351437119488)*t+1040796318720)*t+2264077184512)*t+3590439846592)*t+4048076833888)*t+3080092286952)*t+1420063111363)*t+300018806958)*y+(-((((((((((((4194304*t+125829120)*t+1729626112)*t+14404943872)*t+80956243968)*t+323448659968)*t+942038488064)*t+2015218653184)*t+3142594028864)*t+3484008384640)*t+2606527962408)*t+1181546804041)*t+245420352551))*z
  | 17 => (-((((((((((((8388608*t+251658240)*t+3460300800)*t+28835840000)*t+162201632768)*t+648807055360)*t+1892357740544)*t+4055068764160)*t+6336090175872)*t+7040181118720)*t+5280227595216)*t+2400163592078)*t+500051495095))*y+((((((((((((8388608*t+247463936)*t+3346006016)*t+27420000256)*t+151677206528)*t+596646952960)*t+1711380072448)*t+3606495261696)*t+5541824179328)*t+6055603777216)*t+4466465044336)*t+1996561006874)*t+409050404087)*z
  | 18 => ((((((((((((12582912*t+379584512)*t+5248122880)*t+43974656000)*t+248709169152)*t+1000244174848)*t+2933154059264)*t+6319145948672)*t+9926530022464)*t+11088257952608)*t+8360319882168)*t+3820226703441)*t+800070302053)*y+(-((((((((((((12582912*t+373293056)*t+5075632128)*t+41824944128)*t+232633450496)*t+920095612928)*t+2653418560512)*t+5621713914880)*t+8684418208192)*t+9539612161856)*t+7072993006744)*t+3178107810915)*t+654470756638))*z
  | _ => 0
set_option maxHeartbeats 2200000 in
lemma oddEnd0 (t y z:ℝ) (ht:0≤t)
    (hy:|y-(approximation true (2*((2*t+5))))|≤4) (hz:|z-(approximation false (2*((2*t+5))))|≤4) :
    0 < ((((((((((((12582912*t+379584512)*t+5248122880)*t+43974656000)*t+248709169152)*t+1000244174848)*t+2933154059264)*t+6319145948672)*t+9926530022464)*t+11088257952608)*t+8360319882168)*t+3820226703441)*t+800070302053)*y+(-((((((((((((12582912*t+373293056)*t+5075632128)*t+41824944128)*t+232633450496)*t+920095612928)*t+2653418560512)*t+5621713914880)*t+8684418208192)*t+9539612161856)*t+7072993006744)*t+3178107810915)*t+654470756638))*z := by
  rw [abs_le] at hy hz
  have lbY : ((((((((((((12582912*t+379584512)*t+5248122880)*t+43974656000)*t+248709169152)*t+1000244174848)*t+2933154059264)*t+6319145948672)*t+9926530022464)*t+11088257952608)*t+8360319882168)*t+3820226703441)*t+800070302053)*((approximation true (2*((2*t+5))))-4) ≤ ((((((((((((12582912*t+379584512)*t+5248122880)*t+43974656000)*t+248709169152)*t+1000244174848)*t+2933154059264)*t+6319145948672)*t+9926530022464)*t+11088257952608)*t+8360319882168)*t+3820226703441)*t+800070302053)*y := by
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ ((((((((((((12582912*t+379584512)*t+5248122880)*t+43974656000)*t+248709169152)*t+1000244174848)*t+2933154059264)*t+6319145948672)*t+9926530022464)*t+11088257952608)*t+8360319882168)*t+3820226703441)*t+800070302053) from by positivity)
    linarith only [hy]
  have lbZ : (-((((((((((((12582912*t+373293056)*t+5075632128)*t+41824944128)*t+232633450496)*t+920095612928)*t+2653418560512)*t+5621713914880)*t+8684418208192)*t+9539612161856)*t+7072993006744)*t+3178107810915)*t+654470756638))*((approximation false (2*((2*t+5))))+4) ≤ (-((((((((((((12582912*t+373293056)*t+5075632128)*t+41824944128)*t+232633450496)*t+920095612928)*t+2653418560512)*t+5621713914880)*t+8684418208192)*t+9539612161856)*t+7072993006744)*t+3178107810915)*t+654470756638))*z := by
    apply mul_le_mul_of_nonpos_left _ (show (-((((((((((((12582912*t+373293056)*t+5075632128)*t+41824944128)*t+232633450496)*t+920095612928)*t+2653418560512)*t+5621713914880)*t+8684418208192)*t+9539612161856)*t+7072993006744)*t+3178107810915)*t+654470756638)) ≤ 0 from neg_nonpos.mpr (by positivity))
    linarith only [hz]
  have identity : ((((((((((((12582912*t+379584512)*t+5248122880)*t+43974656000)*t+248709169152)*t+1000244174848)*t+2933154059264)*t+6319145948672)*t+9926530022464)*t+11088257952608)*t+8360319882168)*t+3820226703441)*t+800070302053)*((approximation true (2*((2*t+5))))-4)+(-((((((((((((12582912*t+373293056)*t+5075632128)*t+41824944128)*t+232633450496)*t+920095612928)*t+2653418560512)*t+5621713914880)*t+8684418208192)*t+9539612161856)*t+7072993006744)*t+3178107810915)*t+654470756638))*((approximation false (2*((2*t+5))))+4)=(((((((((((((((((8589934592*t+362924736512)*t+7214471315456)*t+89617176985600)*t+779100255944704)*t+5030560967688192)*t+24981013073494016)*t+97449656831180800)*t+302326237889298432)*t+750186001957978112)*t+1488871343072272384)*t+2349974496435568640)*t+2913622040185906688)*t+2778152885968632064)*t+1967329407124753088)*t+974955876041465616)*t+301896169925811696)*t+43979627729896136) := by
    unfold approximation;norm_num only [Bool.false_eq_true,ite_true,ite_false,reduceCtorEq];ring
  calc 0 < (((((((((((((((((8589934592*t+362924736512)*t+7214471315456)*t+89617176985600)*t+779100255944704)*t+5030560967688192)*t+24981013073494016)*t+97449656831180800)*t+302326237889298432)*t+750186001957978112)*t+1488871343072272384)*t+2349974496435568640)*t+2913622040185906688)*t+2778152885968632064)*t+1967329407124753088)*t+974955876041465616)*t+301896169925811696)*t+43979627729896136) := by positivity
       _ = ((((((((((((12582912*t+379584512)*t+5248122880)*t+43974656000)*t+248709169152)*t+1000244174848)*t+2933154059264)*t+6319145948672)*t+9926530022464)*t+11088257952608)*t+8360319882168)*t+3820226703441)*t+800070302053)*((approximation true (2*((2*t+5))))-4)+(-((((((((((((12582912*t+373293056)*t+5075632128)*t+41824944128)*t+232633450496)*t+920095612928)*t+2653418560512)*t+5621713914880)*t+8684418208192)*t+9539612161856)*t+7072993006744)*t+3178107810915)*t+654470756638))*((approximation false (2*((2*t+5))))+4) := identity.symm
       _ ≤ _ := add_le_add lbY lbZ
set_option maxHeartbeats 2200000 in
lemma oddEnd1 (t y z:ℝ) (ht:0≤t)
    (hy:|y-(approximation true (2*((2*t+5))))|≤4) (hz:|z-(approximation false (2*((2*t+5))))|≤4) :
    0 < (-((((((((((((20971520*t+631242752)*t+8708423680)*t+72810496000)*t+410910801920)*t+1649051230208)*t+4825511799808)*t+10374214712832)*t+16262620198336)*t+18128439071328)*t+13640547477384)*t+6220390295519)*t+1300121797148))*y+((((((((((((20971520*t+620756992)*t+8421638144)*t+69244944384)*t+384310657024)*t+1516742565888)*t+4364798632960)*t+9228209176576)*t+14226242387520)*t+15595215939072)*t+11539458051080)*t+5174668817789)*t+1063521160725)*z := by
  rw [abs_le] at hy hz
  have lbY : (-((((((((((((20971520*t+631242752)*t+8708423680)*t+72810496000)*t+410910801920)*t+1649051230208)*t+4825511799808)*t+10374214712832)*t+16262620198336)*t+18128439071328)*t+13640547477384)*t+6220390295519)*t+1300121797148))*((approximation true (2*((2*t+5))))+4) ≤ (-((((((((((((20971520*t+631242752)*t+8708423680)*t+72810496000)*t+410910801920)*t+1649051230208)*t+4825511799808)*t+10374214712832)*t+16262620198336)*t+18128439071328)*t+13640547477384)*t+6220390295519)*t+1300121797148))*y := by
    apply mul_le_mul_of_nonpos_left _ (show (-((((((((((((20971520*t+631242752)*t+8708423680)*t+72810496000)*t+410910801920)*t+1649051230208)*t+4825511799808)*t+10374214712832)*t+16262620198336)*t+18128439071328)*t+13640547477384)*t+6220390295519)*t+1300121797148)) ≤ 0 from neg_nonpos.mpr (by positivity))
    linarith only [hy]
  have lbZ : ((((((((((((20971520*t+620756992)*t+8421638144)*t+69244944384)*t+384310657024)*t+1516742565888)*t+4364798632960)*t+9228209176576)*t+14226242387520)*t+15595215939072)*t+11539458051080)*t+5174668817789)*t+1063521160725)*((approximation false (2*((2*t+5))))-4) ≤ ((((((((((((20971520*t+620756992)*t+8421638144)*t+69244944384)*t+384310657024)*t+1516742565888)*t+4364798632960)*t+9228209176576)*t+14226242387520)*t+15595215939072)*t+11539458051080)*t+5174668817789)*t+1063521160725)*z := by
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ ((((((((((((20971520*t+620756992)*t+8421638144)*t+69244944384)*t+384310657024)*t+1516742565888)*t+4364798632960)*t+9228209176576)*t+14226242387520)*t+15595215939072)*t+11539458051080)*t+5174668817789)*t+1063521160725) from by positivity)
    linarith only [hz]
  have identity : (-((((((((((((20971520*t+631242752)*t+8708423680)*t+72810496000)*t+410910801920)*t+1649051230208)*t+4825511799808)*t+10374214712832)*t+16262620198336)*t+18128439071328)*t+13640547477384)*t+6220390295519)*t+1300121797148))*((approximation true (2*((2*t+5))))+4)+((((((((((((20971520*t+620756992)*t+8421638144)*t+69244944384)*t+384310657024)*t+1516742565888)*t+4364798632960)*t+9228209176576)*t+14226242387520)*t+15595215939072)*t+11539458051080)*t+5174668817789)*t+1063521160725)*((approximation false (2*((2*t+5))))-4)=(((((((((((((((((8589934592*t+371514671104)*t+7560216182784)*t+96140158566400)*t+855671738204160)*t+5656527520137216)*t+28759789414645760)*t+114874583530078208)*t+364936006416465920)*t+927342004974190592)*t+1884928465760477184)*t+3047250376547672064)*t+3870171164404418048)*t+3780541981697529600)*t+2743023280269088448)*t+1392996863547123152)*t+442077937111507408)*t+66014209723955808) := by
    unfold approximation;norm_num only [Bool.false_eq_true,ite_true,ite_false,reduceCtorEq];ring
  calc 0 < (((((((((((((((((8589934592*t+371514671104)*t+7560216182784)*t+96140158566400)*t+855671738204160)*t+5656527520137216)*t+28759789414645760)*t+114874583530078208)*t+364936006416465920)*t+927342004974190592)*t+1884928465760477184)*t+3047250376547672064)*t+3870171164404418048)*t+3780541981697529600)*t+2743023280269088448)*t+1392996863547123152)*t+442077937111507408)*t+66014209723955808) := by positivity
       _ = (-((((((((((((20971520*t+631242752)*t+8708423680)*t+72810496000)*t+410910801920)*t+1649051230208)*t+4825511799808)*t+10374214712832)*t+16262620198336)*t+18128439071328)*t+13640547477384)*t+6220390295519)*t+1300121797148))*((approximation true (2*((2*t+5))))+4)+((((((((((((20971520*t+620756992)*t+8421638144)*t+69244944384)*t+384310657024)*t+1516742565888)*t+4364798632960)*t+9228209176576)*t+14226242387520)*t+15595215939072)*t+11539458051080)*t+5174668817789)*t+1063521160725)*((approximation false (2*((2*t+5))))-4) := identity.symm
       _ ≤ _ := add_le_add lbY lbZ
set_option maxHeartbeats 2200000 in
lemma oddPath (t:ℕ) : ∀ i≤16,
    (complete (value (2*(2*t+5))) i).map Int.floor=some (oddDigit t i) := by
  let n:ℕ:=2*(2*t+5)
  let y:=theta true n*(n:ℝ)^29
  let z:=theta false n*(n:ℝ)^29
  have nn : 2≤n := by dsimp [n];omega
  have ht : 0≤(t:ℝ) := Nat.cast_nonneg t
  have hy:=theta_bounds true n nn
  have hz:=theta_bounds false n nn
  have cast : (n:ℝ)=2*((2*(t:ℝ)+5)) := by dsimp [n];push_cast;ring
  change |y-approximation true (n:ℝ)|≤4 at hy
  change |z-approximation false (n:ℝ)|≤4 at hz
  rw [cast] at hy hz
  apply endpoint_digits (oddDigit t) (oddRem t y z) 16
  · simp only [oddRem,one_mul,zero_mul,add_zero,zero_add]
    change theta true n / theta false n = y/z
    dsimp only [y,z];rw [mul_div_mul_right _ _ (by positivity : (n:ℝ)^29≠0)]
  · intro i hi;interval_cases i <;> change _ = _ <;> norm_num [oddRem,oddDigit] <;> push_cast <;> ring
  · intro i hi ip;interval_cases i <;> norm_num [oddDigit] <;> rw [← sub_nonneg] <;> ring_nf <;> positivity
  · convert oddEnd0 (t:ℝ) y z ht hy hz using 1 <;> simp only [oddRem] <;> ring
  · apply sub_pos.mp
    convert oddEnd1 (t:ℝ) y z ht hy hz using 1 <;> simp only [oddRem] <;> ring
end OMA.S_oeis_a215594

namespace OMA.S_oeis_a215594
def evenDigit (t:ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => (2*t+5)
  | 3 => 2
  | 4 => ((8*t+48)*t+71)
  | 5 => 1
  | 6 => 1
  | 7 => (2*t+5)
  | 8 => (8*t+26)
  | 9 => (2*t+5)
  | 10 => 2
  | 11 => ((8*t+52)*t+84)
  | 12 => (((128*t+1088)*t+3096)*t+2946)
  | 13 => (1*t+3)
  | 14 => 7
  | 15 => 1
  | 16 => (1*t+1)
  | _ => 0
noncomputable def evenRem (t y z:ℝ) : ℕ → ℝ
  | 0 => 1*y+0*z
  | 1 => 0*y+1*z
  | 2 => 1*y+0*z
  | 3 => (-1)*y+1*z
  | 4 => (2*t+6)*y+(-(2*t+5))*z
  | 5 => (-(4*t+13))*y+(4*t+11)*z
  | 6 => (((32*t+296)*t+910)*t+929)*y+(-(((32*t+280)*t+814)*t+786))*z
  | 7 => (-(((32*t+296)*t+914)*t+942))*y+(((32*t+280)*t+818)*t+797)*z
  | 8 => (((64*t+592)*t+1824)*t+1871)*y+(-(((64*t+560)*t+1632)*t+1583))*z
  | 9 => (-((((128*t+1536)*t+6904)*t+13776)*t+10297))*y+((((128*t+1472)*t+6344)*t+12144)*t+8712)*z
  | 10 => (((((1024*t+15616)*t+95232)*t+290304)*t+442376)*t+269593)*y+(-(((((1024*t+15104)*t+89088)*t+262656)*t+387072)*t+228095))*z
  | 11 => (-((((((2048*t+36352)*t+268672)*t+1058304)*t+2343176)*t+2764842)*t+1358262))*y+((((((2048*t+35328)*t+253824)*t+972224)*t+2093768)*t+2403694)*t+1149187)*z
  | 12 => ((((((4096*t+73728)*t+552960)*t+2211840)*t+4976656)*t+5972060)*t+2986117)*y+(-((((((4096*t+71680)*t+522752)*t+2033536)*t+4450192)*t+5194460)*t+2526469))*z
  | 13 => (-((((((((32768*t+802816)*t+8603648)*t+52678144)*t+201546240)*t+493415456)*t+754818336)*t+659695966)*t+252192090))*y+((((((((32768*t+786432)*t+8255488)*t+49507840)*t+185510400)*t+444754912)*t+666233568)*t+570114722)*t+213372583)*z
  | 14 => (((((((((((4194304*t+138412032)*t+2076180480)*t+18685624320)*t+112113729536)*t+470877372416)*t+1412629808128)*t+3027053460992)*t+4540551512000)*t+4540503499168)*t+2724256998536)*t+742960883257)*y+(-(((((((((((4194304*t+136314880)*t+2013790208)*t+17850302464)*t+105485680640)*t+436360888320)*t+1289361607680)*t+2721312175104)*t+4020505638976)*t+3959953091136)*t+2340164682440)*t+628598155987))*z
  | 15 => (-((((((((((((4194304*t+150994944)*t+2491416576)*t+24914165760)*t+168170635264)*t+807219363840)*t+2825270529024)*t+7264995563520)*t+13621913441216)*t+18162651450624)*t+16346522314376)*t+8916391574831)*t+2229134841861))*y+((((((((((((4194304*t+148897792)*t+2422734848)*t+23891673088)*t+159036620800)*t+752818716672)*t+2598452528128)*t+6589446505984)*t+12184627674688)*t+16021914762976)*t+14220690189416)*t+7649662318029)*t+1886007840544)*z
  | 16 => ((((((((((((29360128*t+1061158912)*t+17578328064)*t+176475340800)*t+1195880071168)*t+5762649276416)*t+20247771075584)*t+52267598752768)*t+98380447549504)*t+131679111666368)*t+118966159699800)*t+65138998022353)*t+16346904776284)*y+(-((((((((((((29360128*t+1046478848)*t+17095458816)*t+169255501824)*t+1131106648064)*t+5375216697344)*t+18625528585216)*t+47415487149568)*t+88013705897920)*t+116173908979808)*t+103504784417048)*t+55887800908643)*t+13830653039795))*z
  | 17 => (-((((((((((((33554432*t+1212153856)*t+20069744640)*t+201389506560)*t+1364050706432)*t+6569868640256)*t+23073041604608)*t+59532594316288)*t+112002360990720)*t+149841763116992)*t+135312682014176)*t+74055389597184)*t+18576039618145))*y+((((((((((((33554432*t+1195376640)*t+19518193664)*t+193147174912)*t+1290143268864)*t+6128035414016)*t+21223981113344)*t+54004933655552)*t+100198333572608)*t+132195823742784)*t+117725474606464)*t+63537463226672)*t+15716660880339)*z
  | 18 => (((((((((((((33554432*t+1275068416)*t+22343057408)*t+239037579264)*t+1741915553792)*t+9129799417856)*t+35405559521280)*t+102853406996480)*t+223802554059776)*t+360224571657216)*t+416833556797536)*t+328334231311160)*t+157770427237682)*t+34922944394429)*y+(-(((((((((((((33554432*t+1258291200)*t+21760049152)*t+229760827392)*t+1652545945600)*t+8549285330944)*t+32727233224704)*t+93854443354112)*t+201618754377728)*t+320407863213312)*t+366095207329056)*t+284767722250184)*t+135141925015654)*t+29547313920134))*z
  | _ => 0
set_option maxHeartbeats 2200000 in
lemma evenEnd0 (t y z:ℝ) (ht:0≤t)
    (hy:|y-(approximation true (2*((2*t+6))))|≤4) (hz:|z-(approximation false (2*((2*t+6))))|≤4) :
    0 < (((((((((((((33554432*t+1275068416)*t+22343057408)*t+239037579264)*t+1741915553792)*t+9129799417856)*t+35405559521280)*t+102853406996480)*t+223802554059776)*t+360224571657216)*t+416833556797536)*t+328334231311160)*t+157770427237682)*t+34922944394429)*y+(-(((((((((((((33554432*t+1258291200)*t+21760049152)*t+229760827392)*t+1652545945600)*t+8549285330944)*t+32727233224704)*t+93854443354112)*t+201618754377728)*t+320407863213312)*t+366095207329056)*t+284767722250184)*t+135141925015654)*t+29547313920134))*z := by
  rw [abs_le] at hy hz
  have lbY : (((((((((((((33554432*t+1275068416)*t+22343057408)*t+239037579264)*t+1741915553792)*t+9129799417856)*t+35405559521280)*t+102853406996480)*t+223802554059776)*t+360224571657216)*t+416833556797536)*t+328334231311160)*t+157770427237682)*t+34922944394429)*((approximation true (2*((2*t+6))))-4) ≤ (((((((((((((33554432*t+1275068416)*t+22343057408)*t+239037579264)*t+1741915553792)*t+9129799417856)*t+35405559521280)*t+102853406996480)*t+223802554059776)*t+360224571657216)*t+416833556797536)*t+328334231311160)*t+157770427237682)*t+34922944394429)*y := by
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ (((((((((((((33554432*t+1275068416)*t+22343057408)*t+239037579264)*t+1741915553792)*t+9129799417856)*t+35405559521280)*t+102853406996480)*t+223802554059776)*t+360224571657216)*t+416833556797536)*t+328334231311160)*t+157770427237682)*t+34922944394429) from by positivity)
    linarith only [hy]
  have lbZ : (-(((((((((((((33554432*t+1258291200)*t+21760049152)*t+229760827392)*t+1652545945600)*t+8549285330944)*t+32727233224704)*t+93854443354112)*t+201618754377728)*t+320407863213312)*t+366095207329056)*t+284767722250184)*t+135141925015654)*t+29547313920134))*((approximation false (2*((2*t+6))))+4) ≤ (-(((((((((((((33554432*t+1258291200)*t+21760049152)*t+229760827392)*t+1652545945600)*t+8549285330944)*t+32727233224704)*t+93854443354112)*t+201618754377728)*t+320407863213312)*t+366095207329056)*t+284767722250184)*t+135141925015654)*t+29547313920134))*z := by
    apply mul_le_mul_of_nonpos_left _ (show (-(((((((((((((33554432*t+1258291200)*t+21760049152)*t+229760827392)*t+1652545945600)*t+8549285330944)*t+32727233224704)*t+93854443354112)*t+201618754377728)*t+320407863213312)*t+366095207329056)*t+284767722250184)*t+135141925015654)*t+29547313920134)) ≤ 0 from neg_nonpos.mpr (by positivity))
    linarith only [hz]
  have identity : (((((((((((((33554432*t+1275068416)*t+22343057408)*t+239037579264)*t+1741915553792)*t+9129799417856)*t+35405559521280)*t+102853406996480)*t+223802554059776)*t+360224571657216)*t+416833556797536)*t+328334231311160)*t+157770427237682)*t+34922944394429)*((approximation true (2*((2*t+6))))-4)+(-(((((((((((((33554432*t+1258291200)*t+21760049152)*t+229760827392)*t+1652545945600)*t+8549285330944)*t+32727233224704)*t+93854443354112)*t+201618754377728)*t+320407863213312)*t+366095207329056)*t+284767722250184)*t+135141925015654)*t+29547313920134))*((approximation false (2*((2*t+6))))+4)=((((((((((((((((8589934592*t+414464344064)*t+9373497688064)*t+131897975898112)*t+1292493047988224)*t+9352418416394240)*t+51692597381431296)*t+222624354601795584)*t+755001543797571584)*t+2023015595119001600)*t+4268580767850377216)*t+7017973626118043648)*t+8813628788606667776)*t+8173564404709021824)*t+5278759996572538576)*t+2121222928422636288)*t+399550637578179908) := by
    unfold approximation;norm_num only [Bool.false_eq_true,ite_true,ite_false,reduceCtorEq];ring
  calc 0 < ((((((((((((((((8589934592*t+414464344064)*t+9373497688064)*t+131897975898112)*t+1292493047988224)*t+9352418416394240)*t+51692597381431296)*t+222624354601795584)*t+755001543797571584)*t+2023015595119001600)*t+4268580767850377216)*t+7017973626118043648)*t+8813628788606667776)*t+8173564404709021824)*t+5278759996572538576)*t+2121222928422636288)*t+399550637578179908) := by positivity
       _ = (((((((((((((33554432*t+1275068416)*t+22343057408)*t+239037579264)*t+1741915553792)*t+9129799417856)*t+35405559521280)*t+102853406996480)*t+223802554059776)*t+360224571657216)*t+416833556797536)*t+328334231311160)*t+157770427237682)*t+34922944394429)*((approximation true (2*((2*t+6))))-4)+(-(((((((((((((33554432*t+1258291200)*t+21760049152)*t+229760827392)*t+1652545945600)*t+8549285330944)*t+32727233224704)*t+93854443354112)*t+201618754377728)*t+320407863213312)*t+366095207329056)*t+284767722250184)*t+135141925015654)*t+29547313920134))*((approximation false (2*((2*t+6))))+4) := identity.symm
       _ ≤ _ := add_le_add lbY lbZ
set_option maxHeartbeats 2200000 in
lemma evenEnd1 (t y z:ℝ) (ht:0≤t)
    (hy:|y-(approximation true (2*((2*t+6))))|≤4) (hz:|z-(approximation false (2*((2*t+6))))|≤4) :
    0 < (-(((((((((((((33554432*t+1308622848)*t+23555211264)*t+259107323904)*t+1943305060352)*t+10493850124288)*t+41975428161536)*t+125926448601088)*t+283335148376064)*t+472226932647936)*t+566675319914528)*t+463646913325336)*t+231825816834866)*t+53498984012574))*y+(((((((((((((33554432*t+1291845632)*t+22955425792)*t+249279021056)*t+1845693120512)*t+9839428599808)*t+38855268638720)*t+115078424467456)*t+255623688033280)*t+420606196785920)*t+498291031071840)*t+402493196856648)*t+198679388242326)*t+45263974800473)*z := by
  rw [abs_le] at hy hz
  have lbY : (-(((((((((((((33554432*t+1308622848)*t+23555211264)*t+259107323904)*t+1943305060352)*t+10493850124288)*t+41975428161536)*t+125926448601088)*t+283335148376064)*t+472226932647936)*t+566675319914528)*t+463646913325336)*t+231825816834866)*t+53498984012574))*((approximation true (2*((2*t+6))))+4) ≤ (-(((((((((((((33554432*t+1308622848)*t+23555211264)*t+259107323904)*t+1943305060352)*t+10493850124288)*t+41975428161536)*t+125926448601088)*t+283335148376064)*t+472226932647936)*t+566675319914528)*t+463646913325336)*t+231825816834866)*t+53498984012574))*y := by
    apply mul_le_mul_of_nonpos_left _ (show (-(((((((((((((33554432*t+1308622848)*t+23555211264)*t+259107323904)*t+1943305060352)*t+10493850124288)*t+41975428161536)*t+125926448601088)*t+283335148376064)*t+472226932647936)*t+566675319914528)*t+463646913325336)*t+231825816834866)*t+53498984012574)) ≤ 0 from neg_nonpos.mpr (by positivity))
    linarith only [hy]
  have lbZ : (((((((((((((33554432*t+1291845632)*t+22955425792)*t+249279021056)*t+1845693120512)*t+9839428599808)*t+38855268638720)*t+115078424467456)*t+255623688033280)*t+420606196785920)*t+498291031071840)*t+402493196856648)*t+198679388242326)*t+45263974800473)*((approximation false (2*((2*t+6))))-4) ≤ (((((((((((((33554432*t+1291845632)*t+22955425792)*t+249279021056)*t+1845693120512)*t+9839428599808)*t+38855268638720)*t+115078424467456)*t+255623688033280)*t+420606196785920)*t+498291031071840)*t+402493196856648)*t+198679388242326)*t+45263974800473)*z := by
    apply mul_le_mul_of_nonneg_left _ (show 0 ≤ (((((((((((((33554432*t+1291845632)*t+22955425792)*t+249279021056)*t+1845693120512)*t+9839428599808)*t+38855268638720)*t+115078424467456)*t+255623688033280)*t+420606196785920)*t+498291031071840)*t+402493196856648)*t+198679388242326)*t+45263974800473) from by positivity)
    linarith only [hz]
  have identity : (-(((((((((((((33554432*t+1308622848)*t+23555211264)*t+259107323904)*t+1943305060352)*t+10493850124288)*t+41975428161536)*t+125926448601088)*t+283335148376064)*t+472226932647936)*t+566675319914528)*t+463646913325336)*t+231825816834866)*t+53498984012574))*((approximation true (2*((2*t+6))))+4)+(((((((((((((33554432*t+1291845632)*t+22955425792)*t+249279021056)*t+1845693120512)*t+9839428599808)*t+38855268638720)*t+115078424467456)*t+255623688033280)*t+420606196785920)*t+498291031071840)*t+402493196856648)*t+198679388242326)*t+45263974800473)*((approximation false (2*((2*t+6))))-4)=((((((((((((((268435456*t+10938744832)*t+206846296064)*t+2405634670592)*t+19223219798016)*t+111647114133504)*t+486006867296256)*t+1610770552406016)*t+4084310692098048)*t+7884292579760128)*t+11405251796933120)*t+11988311889168000)*t+8655101895671536)*t+3841433879325184)*t+790732370105620) := by
    unfold approximation;norm_num only [Bool.false_eq_true,ite_true,ite_false,reduceCtorEq];ring
  calc 0 < ((((((((((((((268435456*t+10938744832)*t+206846296064)*t+2405634670592)*t+19223219798016)*t+111647114133504)*t+486006867296256)*t+1610770552406016)*t+4084310692098048)*t+7884292579760128)*t+11405251796933120)*t+11988311889168000)*t+8655101895671536)*t+3841433879325184)*t+790732370105620) := by positivity
       _ = (-(((((((((((((33554432*t+1308622848)*t+23555211264)*t+259107323904)*t+1943305060352)*t+10493850124288)*t+41975428161536)*t+125926448601088)*t+283335148376064)*t+472226932647936)*t+566675319914528)*t+463646913325336)*t+231825816834866)*t+53498984012574))*((approximation true (2*((2*t+6))))+4)+(((((((((((((33554432*t+1291845632)*t+22955425792)*t+249279021056)*t+1845693120512)*t+9839428599808)*t+38855268638720)*t+115078424467456)*t+255623688033280)*t+420606196785920)*t+498291031071840)*t+402493196856648)*t+198679388242326)*t+45263974800473)*((approximation false (2*((2*t+6))))-4) := identity.symm
       _ ≤ _ := add_le_add lbY lbZ
set_option maxHeartbeats 2200000 in
lemma evenPath (t:ℕ) : ∀ i≤16,
    (complete (value (2*(2*t+6))) i).map Int.floor=some (evenDigit t i) := by
  let n:ℕ:=2*(2*t+6)
  let y:=theta true n*(n:ℝ)^29
  let z:=theta false n*(n:ℝ)^29
  have nn : 2≤n := by dsimp [n];omega
  have ht : 0≤(t:ℝ) := Nat.cast_nonneg t
  have hy:=theta_bounds true n nn
  have hz:=theta_bounds false n nn
  have cast : (n:ℝ)=2*((2*(t:ℝ)+6)) := by dsimp [n];push_cast;ring
  change |y-approximation true (n:ℝ)|≤4 at hy
  change |z-approximation false (n:ℝ)|≤4 at hz
  rw [cast] at hy hz
  apply endpoint_digits (evenDigit t) (evenRem t y z) 16
  · simp only [evenRem,one_mul,zero_mul,add_zero,zero_add]
    change theta true n / theta false n = y/z
    dsimp only [y,z];rw [mul_div_mul_right _ _ (by positivity : (n:ℝ)^29≠0)]
  · intro i hi;interval_cases i <;> change _ = _ <;> norm_num [evenRem,evenDigit] <;> push_cast <;> ring
  · intro i hi ip;interval_cases i <;> norm_num [evenDigit] <;> rw [← sub_nonneg] <;> ring_nf <;> positivity
  · convert evenEnd0 (t:ℝ) y z ht hy hz using 1 <;> simp only [evenRem] <;> ring
  · apply sub_pos.mp
    convert evenEnd1 (t:ℝ) y z ht hy hz using 1 <;> simp only [evenRem] <;> ring
end OMA.S_oeis_a215594

namespace OMA.S_oeis_a215594

theorem concrete (m:ℕ) (hm : 2 ≤ m) :
    (complete (value (2*m)) 4).map Int.floor = some (2*(m:ℤ)^2-1) ∧
    (complete (value (2*m)) 11).map Int.floor = some (2*((m:ℤ)^2+m)) ∧
    (complete (value (2*m)) 12).map Int.floor =
      some (2*(8*(m:ℤ)^3-8*(m:ℤ)^2+6*m-3)) := by
  obtain ⟨t,et⟩ := Nat.exists_eq_add_of_le hm
  rw [add_comm] at et
  subst m
  refine ⟨?_,?_,?_⟩
  · rw [basePath t 4 (by decide)];congr 1;simp [baseDigit];ring
  · rw [basePath t 11 (by decide)];congr 1;simp [baseDigit];ring
  · rw [basePath t 12 (by decide)];congr 1;simp [baseDigit];ring

theorem sixteenth (m:ℕ) (hm : 5 ≤ m) :
    (complete (value (2*m)) 16).map Int.floor =
      some (if m%2=1 then 1 else ((m/2:ℕ):ℤ)-2) := by
  by_cases odd : m%2=1
  · let t := (m-5)/2
    have e : m = 2*t+5 := by dsimp [t];omega
    rw [if_pos odd,e,oddPath t 16 (by decide)];rfl
  · let t := (m-6)/2
    have e : m = 2*t+6 := by dsimp [t];omega
    have d : m/2 = t+3 := by omega
    rw [if_neg odd,d,e,evenPath t 16 (by decide)]
    simp [evenDigit];ring
end OMA.S_oeis_a215594

namespace OMA.S_oeis_a215594
theorem semantic (n:ℕ) : originalValue n=value n := by
  unfold originalValue value
  rw [theta_bilateral true,theta_bilateral false]
  rfl
end OMA.S_oeis_a215594

open OMA.S_oeis_a215594 in
theorem OMA.solution : type_of% @OMA.S_oeis_a215594.main := by
  unfold Statement
  simp only [semantic]
  exact ⟨general,concrete,sixteenth⟩
