import OMAStatements.S_mo_393231
import Mathlib
open OMA.S_mo_393231 Complex Filter Topology Finset
namespace OMA_Helpers
noncomputable section

variable {A B D : Type} [Primcodable A] [Primcodable B] [Primcodable D]
abbrev Q := ℕ × ℕ × ℕ
def v (q : Q) : ℝ := ((q.1 : ℝ) - q.2.1) / (q.2.2 + 1 : ℝ)
def R (f : A → ℝ) := ∃ g : A → Q, Primrec g ∧ ∀ a, v (g a) = f a
def C (f : A → ℂ) := R (fun a => (f a).re) ∧ R (fun a => (f a).im)
variable {f g : A → ℝ} {a b : A → ℕ}
lemma R.comp (hf : R f) {u : B → A} (hu : Primrec u) : R (fun x => f (u x)) := by
  obtain ⟨p,h,e⟩ := hf
  exact ⟨_,h.comp hu,fun _ => e _⟩
lemma rn (h : Primrec a) : R (fun x => (a x : ℝ)) :=
  ⟨_, h.pair (.const (0,0)), by simp [v]⟩
lemma rc (n : ℕ) : R (fun _ : A => (n : ℝ)) := rn (.const n)
lemma rz : R (fun _ : A => (0 : ℝ)) := by simpa using (rc (A := A) 0)
lemma ro : R (fun _ : A => (1 : ℝ)) := by simpa using (rc (A := A) 1)
lemma R.neg (hf : R f) : R (fun x => -f x) := by
  obtain ⟨p,h,e⟩ := hf
  exact ⟨_,(Primrec.fst.comp (Primrec.snd.comp h)).pair
    ((Primrec.fst.comp h).pair (Primrec.snd.comp (Primrec.snd.comp h))), fun x => by dsimp only; rw [← e]; simp [v, ← neg_div]⟩
lemma R.bin (hf : R f) (hg : R g) :
    R (fun x => f x + g x) ∧ R (fun x => f x * g x) := by
  obtain ⟨p,h,e⟩ := hf
  obtain ⟨q,k,d⟩ := hg
  have i := Primrec.fst.comp h
  have j := Primrec.fst.comp (Primrec.snd.comp h)
  have l := Primrec.snd.comp (Primrec.snd.comp h)
  have u := Primrec.fst.comp k
  have w := Primrec.fst.comp (Primrec.snd.comp k)
  have t := Primrec.snd.comp (Primrec.snd.comp k)
  have m := Primrec.nat_add.comp l (.const 1)
  have n := Primrec.nat_add.comp t (.const 1)
  have den := Primrec.nat_add.comp (Primrec.nat_mul.comp l n) t
  constructor
  · refine ⟨_, (Primrec.nat_add.comp (Primrec.nat_mul.comp i n) (Primrec.nat_mul.comp u m)).pair
      ((Primrec.nat_add.comp (Primrec.nat_mul.comp j n) (Primrec.nat_mul.comp w m)).pair den), fun x => ?_⟩
    dsimp only; rw [← e, ← d]
    simp only [v,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    field_simp
    <;> ring
  · refine ⟨_, (Primrec.nat_add.comp (Primrec.nat_mul.comp i u) (Primrec.nat_mul.comp j w)).pair
      ((Primrec.nat_add.comp (Primrec.nat_mul.comp j u) (Primrec.nat_mul.comp i w)).pair den), fun x => ?_⟩
    dsimp only; rw [← e, ← d]
    simp only [v,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    field_simp
    <;> ring
lemma R.add (hf : R f) (hg : R g) : R (fun x => f x + g x) := (hf.bin hg).1
lemma R.mul (hf : R f) (hg : R g) : R (fun x => f x * g x) := (hf.bin hg).2
lemma R.sub (hf : R f) (hg : R g) : R (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma R.lt (hf : R f) (hg : R g) : PrimrecPred (fun x => f x < g x) := by
  obtain ⟨p,h,e⟩ := hf.sub hg
  refine (Primrec.nat_lt.comp (Primrec.fst.comp h) (Primrec.fst.comp (Primrec.snd.comp h))).of_eq ?_
  intro x
  have he := e x
  dsimp [v] at he
  rw [← sub_neg (a := f x), ← he, div_lt_iff₀ (by positivity), zero_mul, sub_neg]
  simp
lemma R.ite {P : A → Prop} [DecidablePred P] (hp : PrimrecPred P) (hf : R f) (hg : R g) :
    R (fun x => if P x then f x else g x) := by
  obtain ⟨p,h,e⟩ := hf
  obtain ⟨q,k,d⟩ := hg
  exact ⟨_, Primrec.ite hp h k, fun x => by dsimp; split <;> simp [*, e,d]⟩
lemma R.posInv (hf : R f) : R (fun x => if 0 < f x then (f x)⁻¹ else 0) := by
  obtain ⟨p,h,e⟩ := hf
  have i := Primrec.fst.comp h
  have j := Primrec.fst.comp (Primrec.snd.comp h)
  have l := Primrec.snd.comp (Primrec.snd.comp h)
  refine ⟨_, Primrec.ite (Primrec.nat_lt.comp j i)
    ((Primrec.nat_add.comp l (.const 1)).pair ((Primrec.const 0).pair
    (Primrec.nat_sub.comp (Primrec.nat_sub.comp i j) (.const 1)))) (.const (0,0,0)), fun x => ?_⟩
  simp only [← e,v,div_pos_iff_of_pos_right (show (0:ℝ) < (p x).2.2 + 1 by positivity),
    sub_pos,Nat.cast_lt]
  split
  · rename_i hlt
    rw [Nat.cast_sub (by omega), Nat.cast_sub hlt.le]
    push_cast
    rw [inv_div]
    simp
  · simp
lemma R.inv (hf : R f) : R (fun x => (f x)⁻¹) := by
  have h : (fun x => (f x)⁻¹) = fun x =>
      (if 0 < f x then (f x)⁻¹ else 0) - (if 0 < -f x then (-f x)⁻¹ else 0) := by
    funext x
    rcases lt_trichotomy 0 (f x) with t|t|t
    · simp [t,not_lt.mpr t.le]
    · simp [← t]
    · simp [t,not_lt.mpr t.le]
  rw [h]
  exact hf.posInv.sub hf.neg.posInv
lemma R.div (hf : R f) (hg : R g) : R (fun x => f x / g x) := by
  simp only [div_eq_mul_inv]
  exact hf.mul hg.inv

abbrev G := Q × Q
def val (q : G) : ℂ := ⟨v q.1,v q.2⟩
variable {F H : A → ℂ}
lemma C.code (h : C F) : ∃ p : A → G, Primrec p ∧ ∀ x, val (p x) = F x := by
  obtain ⟨⟨a,ha,e⟩,b,hb,d⟩ := h
  exact ⟨_,ha.pair hb,fun x => Complex.ext (e x) (d x)⟩
lemma cv {p : A → G} (h : Primrec p) : C (fun x => val (p x)) :=
  ⟨⟨_,Primrec.fst.comp h,fun _ => rfl⟩,⟨_,Primrec.snd.comp h,fun _ => rfl⟩⟩
lemma C.comp (h : C F) {p : B → A} (k : Primrec p) : C (fun x => F (p x)) :=
  ⟨h.1.comp k,h.2.comp k⟩
lemma R.c (h : R f) : C (fun x => (f x : ℂ)) := ⟨h,rz⟩
lemma C.add (h : C F) (k : C H) : C (fun x => F x + H x) :=
  ⟨h.1.add k.1,h.2.add k.2⟩
lemma C.sub (h : C F) (k : C H) : C (fun x => F x - H x) :=
  ⟨h.1.sub k.1,h.2.sub k.2⟩
lemma C.mul (h : C F) (k : C H) : C (fun x => F x * H x) :=
  ⟨(h.1.mul k.1).sub (h.2.mul k.2),(h.1.mul k.2).add (h.2.mul k.1)⟩
lemma C.ite {P : A → Prop} [DecidablePred P] (hp : PrimrecPred P) (hf : C F) (hg : C H) :
    C (fun x => if P x then F x else H x) := by
  simp only [C,apply_ite Complex.re,apply_ite Complex.im]
  exact ⟨R.ite hp hf.1 hg.1,R.ite hp hf.2 hg.2⟩

lemma cz : C (fun _ : A => (0 : ℂ)) := ⟨rz,rz⟩
lemma co : C (fun _ : A => (1 : ℂ)) := ⟨ro,rz⟩
lemma crec {T : A → ℕ → ℂ} {step : A → ℕ → ℂ → ℂ}
    (init : C fun x => T x 0)
    (hs : C fun x : A × ℕ × G => step x.1 x.2.1 (val x.2.2))
    (eq : ∀ x n, T x (n+1) = step x n (T x n)) (ha : Primrec a) :
    C fun x => T x (a x) := by
  obtain ⟨p,hp,e⟩ := init.code
  obtain ⟨q,hq,d⟩ := hs.code
  let L (x : A) := Nat.rec (motive := fun _ => G) (p x) (fun i r => q (x,i,r))
  have hl : Primrec (fun x => L x (a x)) :=
    Primrec.nat_rec' (h := fun x y => q (x,y)) ha hp hq
  have he (x : A) (n : ℕ) : val (L x n) = T x n := by
    induction n with
    | zero => exact e x
    | succ i ih =>
      change val (q (x,i,L x i)) = _
      rw [d,eq]
      dsimp only
      rw [ih]
  simpa only [he] using cv hl
lemma csum {u : A → ℕ → ℂ} (ha : Primrec a)
    (hu : C fun x : A × ℕ => u x.1 x.2) : C fun x => ∑ i ∈ range (a x), u x i := by
  refine crec (T := fun x n => ∑ i ∈ range n, u x i)
    (step := fun x n z => z + u x n) (by simpa using (cz (A := A))) ?_
    (fun x n => sum_range_succ _ _) ha
  exact (cv (Primrec.snd.comp Primrec.snd)).add
    (hu.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
lemma cprod {u : A → ℕ → ℂ} (ha : Primrec a)
    (hu : C fun x : A × ℕ => u x.1 x.2) : C fun x => ∏ i ∈ range (a x), u x i := by
  refine crec (T := fun x n => ∏ i ∈ range n, u x i)
    (step := fun x n z => z * u x n) (by simpa using (co (A := A))) ?_
    (fun x n => prod_range_succ _ _) ha
  exact (cv (Primrec.snd.comp Primrec.snd)).mul
    (hu.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
lemma rsum {u : A → ℕ → ℝ} (ha : Primrec a)
    (hu : R fun x : A × ℕ => u x.1 x.2) : R fun x => ∑ i ∈ range (a x), u x i := by
  simpa using (csum (u := fun x i => (u x i : ℂ)) ha hu.c).1
lemma R.pow (hf : R f) (ha : Primrec a) : R fun x => f x ^ a x := by
  simpa [← Complex.ofReal_pow] using (cprod (u := fun x _ => (f x : ℂ)) ha (hf.c.comp .fst)).1

def node (i : ℕ) : ℝ := 2 + 1 / (i + 1 : ℝ)
lemma node_bounds (i : ℕ) : 2 ≤ node i ∧ node i ≤ 3 := by
  unfold node
  have : 1 / (i + 1 : ℝ) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith [(Nat.cast_nonneg (α := ℝ) i)]
  constructor <;> linarith [show (0:ℝ) < 1 / (i + 1 : ℝ) by positivity]
lemma rnode (h : Primrec a) : R fun x => node (a x) := by
  simpa [node] using (rc (A := A) 2).add (ro.div ((rn h).add ro))
def term (i m : ℕ) : ℝ := 1 / (m + 1 : ℝ) ^ node i
lemma term_bounds (i m : ℕ) : 0 ≤ term i m ∧ term i m ≤ 1 := by
  unfold term
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
    (Real.one_le_rpow (by simp) (by linarith [(node_bounds i).1])) |>.trans (by norm_num)⟩
def rounded (i m d : ℕ) : ℝ := (⌊term i m * d⌋₊ : ℝ) / d
lemma rround {c : A → ℕ} (hi : Primrec a) (hm : Primrec b) (hd : Primrec c) :
    R fun x => rounded (a x) (b x) (c x) := by
  unfold rounded
  refine R.div ?_ (rn hd)
  let P (x : A × ℕ) := (c x.1 : ℝ) ^ (a x.1 + 1) <
    (x.2 + 1 : ℝ) ^ (a x.1 + 1) * (b x.1 + 1 : ℝ) ^ (2 * (a x.1 + 1) + 1)
  have he : Primrec (fun x : A × ℕ => a x.1 + 1) :=
    Primrec.nat_add.comp (hi.comp .fst) (.const 1)
  have hp : PrimrecPred P := ((rn (hd.comp .fst)).pow he).lt
    ((((rn Primrec.snd).add ro).pow he).mul (((rn (hm.comp .fst)).add ro).pow
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) he) (.const 1))))
  letI : DecidablePred P := Classical.decPred _
  have hr := rsum (u := fun x j => if P (x,j) then (0:ℝ) else 1) hd (R.ite hp rz ro)
  convert hr using 1
  funext x
  let k := ⌊term (a x) (b x) * c x⌋₊
  have hk : k ≤ c x := Nat.floor_le_of_le (by
    simpa using mul_le_mul_of_nonneg_right (term_bounds (a x) (b x)).2 (Nat.cast_nonneg (α := ℝ) (c x)))
  have eq (j : ℕ) : P (x,j) ↔ ¬ j < k := by
    rw [← Nat.succ_le_iff, Nat.le_floor_iff (by exact mul_nonneg (term_bounds _ _).1 (by positivity)),
      not_le]
    unfold term
    rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity),
      ← pow_lt_pow_iff_left₀ (by positivity) (by positivity) (show a x + 1 ≠ 0 by omega),
      mul_pow, ← Real.rpow_mul_natCast (by positivity)]
    have ee : node (a x) * ((a x + 1 : ℕ) : ℝ) = ((2 * (a x + 1) + 1 : ℕ) : ℝ) := by
      unfold node
      push_cast
      field_simp
    rw [ee, Real.rpow_natCast]
    simp [P]
  simp only [eq, ite_not, ← sum_filter]
  have : (range (c x)).filter (· < k) = range k := by ext; simp; omega
  rw [this]
  simp [k]

def sample (i k : ℕ) := (node i - 1) * ∑ m ∈ range k, rounded i m (k*k)
lemma rsample (hi : Primrec a) (hk : Primrec b) : R fun x => sample (a x) (b x) :=
  ((rnode hi).sub ro).mul (rsum (u := fun x m => rounded (a x) m (b x*b x)) hk
    (rround (hi.comp .fst) .snd ((Primrec.nat_mul.comp hk hk).comp .fst)))
lemma reg {z : ℂ} (h : z ≠ 1) : riemannZeta₁ z = (z - 1) * riemannZeta z := by
  rw [riemannZeta_eq_inv_sub_mul h, mul_inv_cancel_left₀ (sub_ne_zero.mpr h)]
lemma sample_err (i k : ℕ) (hk : 0 < k) :
    ‖riemannZeta₁ (node i) - sample i k‖ ≤ 4 / (k : ℝ) := by
  have hn := node_bounds i
  have hn' : 1 < node i := by linarith
  have ht : Summable (term i) := by
    unfold term
    simpa using (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_rpow.mpr hn')
  have hz : riemannZeta (node i) = ((∑' m, term i m : ℝ) : ℂ) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa), Complex.ofReal_tsum]
    apply tsum_congr
    intro m
    unfold term
    rw [ofReal_div, ofReal_cpow (by positivity)]
    simp
  have tail : ∑' m, term i (m+k) ≤ 1 / (k:ℝ) := by
    apply Real.tsum_le_of_sum_range_le (fun _ => (term_bounds _ _).1)
    intro n
    calc
      _ ≤ ∑ m ∈ range n, (1 / (m + (k:ℝ)) - 1 / ((m+1 : ℕ) + (k:ℝ))) := by
        apply sum_le_sum
        intro m _
        unfold term
        rw [Nat.cast_add]
        refine (one_div_le_one_div_of_le (by positivity)
          (Real.rpow_le_rpow_of_exponent_le (by simp; positivity) hn.1)).trans ?_
        rw [Real.rpow_two, Nat.cast_add, Nat.cast_one, show (m:ℝ)+1+k = m+k+1 by ring]
        field_simp
        <;> nlinarith
      _ ≤ _ := by
        rw [sum_range_sub' (fun m => 1 / ((m:ℝ)+k))]
        simp; positivity
  have er : |(∑' m, term i m) - ∑ m ∈ range k, rounded i m (k*k)| ≤ 2 / (k:ℝ) := by
    rw [← ht.sum_add_tsum_nat_add k, add_sub_right_comm, ← sum_sub_distrib]
    refine (abs_add_le _ _).trans ?_
    rw [show (2:ℝ)/k = 1/k + 1/k by ring]
    apply add_le_add _ (by rw [abs_of_nonneg (tsum_nonneg fun _ => (term_bounds _ _).1)]; exact tail)
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _m ∈ range k, 1 / ((k*k : ℕ) : ℝ) := by
        refine sum_le_sum fun m _ => ?_
        unfold rounded
        have h := Nat.floor_le (mul_nonneg (term_bounds i m).1 (show (0:ℝ) ≤ ((k*k : ℕ) : ℝ) by positivity))
        rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr h)),
          sub_le_iff_le_add, ← add_div, le_div_iff₀ (by positivity)]
        linarith [Nat.lt_floor_add_one (term i m * ((k*k : ℕ) : ℝ))]
      _ = _ := by simp; field_simp
  rw [reg (by intro h; have := congrArg Complex.re h; simp at this; linarith), hz]
  unfold sample
  rw [ofReal_mul,ofReal_sub,ofReal_one]
  rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by linarith : 0 < node i - 1)]
  exact (mul_le_mul (by linarith : node i - 1 ≤ 2) er (abs_nonneg _) (by norm_num)).trans (by ring_nf; exact le_rfl)

def X (i : ℕ) : ℂ := node i
lemma xinj : Function.Injective X := by
  intro i j h
  simpa [X,node,one_div] using h
lemma xb (i : ℕ) : ‖X i‖ ≤ 3 := by
  rw [X,norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [(node_bounds i).1] : 0 ≤ node i)]
  exact (node_bounds i).2
def W (z : ℂ) (n i : ℕ) := (Lagrange.basis (range n) X i).eval z
lemma recur (z : ℂ) (n : ℕ) (u : ℂ → ℂ) :
    u z - ∑ i ∈ range (n+1), W z (n+1) i * u (X i) =
    (z - X n) * (dslope u (X n) z - ∑ i ∈ range n, W z n i * dslope u (X n) (X i)) := by
  have hw : ∑ i ∈ range (n+1), W z (n+1) i = 1 := by
    unfold W
    rw [← Polynomial.eval_finsetSum, Lagrange.sum_basis xinj.injOn (by simp), Polynomial.eval_one]
  rw [mul_sub, ← smul_eq_mul, sub_smul_dslope, mul_sum]
  have h : ∑ i ∈ range (n+1), W z (n+1) i * (u (X i) - u (X n)) =
      ∑ i ∈ range n, (z - X n) * (W z n i * dslope u (X n) (X i)) := by
    rw [sum_range_succ, sub_self,mul_zero,add_zero]
    apply sum_congr rfl
    intro i hi
    have ne : n ≠ i := (mem_range.mp hi).ne'
    have hne := xinj.ne ne.symm
    rw [← sub_smul_dslope,smul_eq_mul]
    unfold W Lagrange.basis
    rw [range_add_one, erase_insert_of_ne ne, prod_insert (by simp), Polynomial.eval_mul]
    simp only [Lagrange.basisDivisor,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_sub,Polynomial.eval_X]
    field_simp
  rw [sum_congr rfl (fun i (_ : i ∈ range (n+1)) => mul_sub (W z (n+1) i) (u (X i)) (u (X n))),
    sum_sub_distrib, ← sum_mul, hw, one_mul] at h
  rw [← h]
  ring

lemma interp (B : ℝ) (hb : 0 ≤ B) (z : ℂ) (hz : ‖z‖ ≤ B) (n : ℕ)
    (u : ℂ → ℂ) (hu : Differentiable ℂ u) (M : ℝ)
    (hm : ∀ w : ℂ, ‖w‖ ≤ 4*(B+3)+3 → ‖u w‖ ≤ M) :
    ‖u z - ∑ i ∈ range n, W z n i * u (X i)‖ ≤ M * (1/2:ℝ)^n := by
  induction n generalizing u M with
  | zero => simpa using hm z (by linarith)
  | succ n ih =>
    let r := 4*(B+3)+3
    have hr : 0 < r := by unfold r; positivity
    have hd : Differentiable ℂ (dslope u (X n)) :=
      differentiableOn_univ.mp ((Complex.differentiableOn_dslope univ_mem).mpr hu.differentiableOn)
    have hM : 0 ≤ M := (norm_nonneg _).trans (hm 0 (by simp; linarith))
    have hD (w : ℂ) (hw : ‖w‖ ≤ r) : ‖dslope u (X n) w‖ ≤ 2*M/(4*(B+3)) := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball (x := (0:ℂ)) (r := r))
        hd.diffContOnCl ?_ (by rw [closure_ball _ hr.ne', Metric.mem_closedBall,dist_zero_right]; exact hw)
      intro y hy
      rw [frontier_ball _ hr.ne',Metric.mem_sphere,dist_zero_right] at hy
      have hy' : 4*(B+3) ≤ ‖y - X n‖ := by
        unfold r at hy
        linarith [norm_sub_norm_le y (X n), xb n]
      rw [le_div_iff₀ (by positivity)]
      calc
        _ ≤ ‖y - X n‖ * ‖dslope u (X n) y‖ := by rw [mul_comm]; gcongr
        _ = ‖u y - u (X n)‖ := by rw [← norm_mul,← smul_eq_mul,sub_smul_dslope]
        _ ≤ _ := by linarith [norm_sub_le (u y) (u (X n)),hm y hy.le,hm (X n) (by linarith [xb n])]
    rw [recur,norm_mul]
    refine (mul_le_mul ((norm_sub_le _ _).trans (add_le_add hz (xb n))) (ih _ hd _ hD)
      (norm_nonneg _) (by positivity)).trans ?_
    rw [pow_succ]
    apply le_of_eq
    field_simp
    <;> ring

lemma R.abs (h : R f) : R (fun x => |f x|) := by
  convert R.ite (h.lt rz) h.neg h using 1
  funext x
  split
  · exact abs_of_neg ‹_›
  · exact abs_of_nonneg (by order)
def L (z : ℂ) := |z.re| + |z.im|
lemma lbound (z : ℂ) : ‖z‖ ≤ L z ∧ L z ≤ 2*‖z‖ :=
  ⟨norm_le_abs_re_add_abs_im _,by unfold L; linarith [abs_re_le_norm z,abs_im_le_norm z]⟩
lemma C.l (h : C F) : R fun x => L (F x) := h.1.abs.add h.2.abs
lemma cw (h : C F) (hn : Primrec a) (hi : Primrec b) : C fun x => W (F x) (a x) (b x) := by
  let u (x : A) (j : ℕ) := if j = b x then (1:ℂ) else
    (((node (b x) - node j)⁻¹ : ℝ) : ℂ) * (F x - X j)
  have he : (fun x => W (F x) (a x) (b x)) = fun x => ∏ j ∈ range (a x), u x j := by
    funext x
    have e : (range (a x)).erase (b x) = (range (a x)).filter (· ≠ b x) := by ext; simp [and_comm]
    unfold W Lagrange.basis
    rw [Polynomial.eval_prod,e,prod_filter]
    apply prod_congr rfl
    intro j _
    simp [u,Lagrange.basisDivisor,X]
  rw [he]
  refine cprod (u := u) hn ?_
  exact C.ite (Primrec.eq.comp .snd (hi.comp .fst)) co
    (((rnode (hi.comp .fst)).sub (rnode .snd)).inv.c.mul
      ((h.comp .fst).sub (rnode .snd).c))
def approxZ (z : ℂ) (n k : ℕ) := ∑ i ∈ range n, W z n i * sample i k
def weight (z : ℂ) (n : ℕ) := ∑ i ∈ range n, L (W z n i)
def err (M : ℕ) (z : ℂ) (n k : ℕ) : ℝ := M * (1/2:ℝ)^n + weight z n * (4/k)
def upper (M : ℕ) (z : ℂ) (n k : ℕ) := L (approxZ z n k) + err M z n k
lemma rupp {c : A → ℕ} (M : ℕ) (h : C F) (hn : Primrec a) (hk : Primrec c) :
    R fun x => upper M (F x) (a x) (c x) := by
  have hw := cw (h.comp (show Primrec (@Prod.fst A ℕ) from .fst)) (hn.comp .fst) Primrec.snd
  have hw' : R fun x => weight (F x) (a x) :=
    rsum (u := fun x i => L (W (F x) (a x) i)) hn hw.l
  have hu : C fun x => approxZ (F x) (a x) (c x) :=
    csum (u := fun x i => W (F x) (a x) i * sample i (c x)) hn
      (hw.mul (rsample .snd (hk.comp .fst)).c)
  have half : R fun _ : A => (1/2:ℝ) := by simpa using (ro (A := A)).div (rc 2)
  have four : R fun _ : A => (4:ℝ) := by simpa using (rc (A := A) 4)
  exact hu.l.add (((rc M).mul (half.pow hn)).add (hw'.mul (four.div (rn hk))))
def Bound (B : ℝ) (M : ℕ) := ∀ w : ℂ, ‖w‖ ≤ 4*(B+3)+3 → ‖riemannZeta₁ w‖ ≤ M
lemma certify {B : ℝ} {M : ℕ} (hm : Bound B M) {z : ℂ} (hz : ‖z‖ ≤ B)
    (n k : ℕ) (hk : 0 < k) :
    ‖riemannZeta₁ z‖ ≤ upper M z n k ∧ upper M z n k ≤ 2*‖riemannZeta₁ z‖ + 3*err M z n k := by
  have hi := interp B ((norm_nonneg z).trans hz) z hz n _ differentiable_riemannZeta₁ M hm
  have hh : ‖riemannZeta₁ z - approxZ z n k‖ ≤ err M z n k := by
    unfold err
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hi ?_)
    unfold approxZ weight
    rw [← sum_sub_distrib,sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    rw [← mul_sub,norm_mul]
    exact mul_le_mul (lbound _).1 (sample_err i k hk) (norm_nonneg _)
      ((norm_nonneg _).trans (lbound _).1)
  unfold upper
  constructor
  · linarith [(lbound (approxZ z n k)).1,norm_sub_norm_le (riemannZeta₁ z) (approxZ z n k)]
  · rw [norm_sub_rev] at hh
    linarith [(lbound (approxZ z n k)).2,norm_sub_norm_le (approxZ z n k) (riemannZeta₁ z)]

lemma denseV : DenseRange v := by
  apply Rat.denseRange_cast.mono
  rintro _ ⟨q,rfl⟩
  refine ⟨(q.num.toNat,(-q.num).toNat,q.den-1),?_⟩
  simp only [v,Rat.cast_def]
  rw [← Nat.cast_one (R := ℝ), ← Nat.cast_add,Nat.sub_add_cancel q.den_pos]
  congr 1
  exact_mod_cast Int.toNat_sub_toNat_neg q.num
lemma denseG : DenseRange val := by
  exact Complex.equivRealProdCLM.symm.surjective.denseRange.comp
    (denseV.prodMap denseV) Complex.equivRealProdCLM.symm.continuous
lemma nearG {z : ℂ} {P : ℂ → Prop} (h : ∀ᶠ w in 𝓝 z, P w) : ∃ q, P (val q) := by
  obtain ⟨s,hs,ho,hz⟩ := mem_nhds_iff.mp h
  obtain ⟨q,hq⟩ := denseG.exists_mem_open ho ⟨z,hz⟩
  exact ⟨q,hs hq⟩
lemma box {z : ℂ} {P : ℂ → Prop} (h : ∀ᶠ w in 𝓝 z, P w) :
    ∃ c r, L (z - val c) < v r ∧ ∀ w, L (w - val c) < v r → P w := by
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp h
  obtain ⟨r,hr⟩ := denseV.exists_mem_open isOpen_Ioo (Set.nonempty_Ioo.mpr (half_pos hε))
  change 0 < v r ∧ v r < ε/2 at hr
  obtain ⟨c,hc⟩ := denseG.exists_mem_open (Metric.isOpen_ball (x := z) (ε := v r/2))
    ⟨z,Metric.mem_ball_self (half_pos hr.1)⟩
  rw [Metric.mem_ball,dist_comm,dist_eq_norm] at hc
  refine ⟨c,r,by linarith [(lbound (z - val c)).2],fun w hw => he ?_⟩
  rw [Metric.mem_ball,dist_comm,dist_eq_norm]
  linarith [norm_sub_le_norm_sub_add_norm_sub z (val c) w, (lbound (w - val c)).1,
    norm_sub_rev w (val c)]
lemma notEv (z : ℂ) : ¬ ∀ᶠ w in 𝓝 z, riemannZeta₁ w = 0 := by
  intro he
  have H : AnalyticOnNhd ℂ riemannZeta₁ Set.univ :=
    fun w _ => differentiable_riemannZeta₁.analyticAt w
  have e := H.eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_const (v := (0:ℂ))) isPreconnected_univ (Set.mem_univ z) he (Set.mem_univ 1)
  simpa using e
lemma local_est (z : ℂ) : ∃ m K : ℕ, 0 < K ∧
    ∀ᶠ w in 𝓝 z, ‖w-z‖^m ≤ K * ‖riemannZeta₁ w‖ := by
  have ha := differentiable_riemannZeta₁.analyticAt z
  obtain ⟨m,g,hg,gn,he⟩ := ha.exists_eventuallyEq_pow_smul_nonzero_iff.mpr (notEv z)
  obtain ⟨K,hK⟩ := exists_nat_gt (1 / ‖g z‖)
  have hk : 0 < (K:ℝ) := lt_trans (by positivity) hK
  refine ⟨m,K,by exact_mod_cast hk,?_⟩
  have ht : ContinuousAt (fun w => (K:ℝ)*‖g w‖) z :=
    continuousAt_const.mul hg.continuousAt.norm
  filter_upwards [he,ht.eventually (lt_mem_nhds ((div_lt_iff₀ (norm_pos_iff.mpr gn)).mp hK))] with w ew hw
  rw [ew,norm_smul,norm_pow,mul_left_comm]
  exact le_mul_of_one_le_right (by positivity) (le_of_lt hw)
lemma smallErr (M : ℕ) (z : ℂ) {ε : ℝ} (hε : 0 < ε) : ∃ n k, 0 < k ∧ err M z n k < ε := by
  have hn : Tendsto (fun n : ℕ => M * (1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num)).const_mul (M:ℝ)
  obtain ⟨n,h⟩ := (hn.eventually (gt_mem_nhds (half_pos hε))).exists
  have ht : Tendsto (fun k : ℕ => weight z n * (4/(k:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop (a := (4:ℝ)) tendsto_natCast_atTop_atTop).const_mul (weight z n)
  obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop 0).and (ht.eventually (gt_mem_nhds (half_pos hε)))).exists
  exact ⟨n,k,hk,by unfold err; exact add_halves ε ▸ (add_lt_add h hk')⟩

abbrev Input := ℕ × ℕ
abbrev Witness := G × ℕ × ℕ
def height (p : Input) : ℝ := (p.1:ℝ) / p.2
def check (c : G) (r : Q) (m K M : ℕ) (p : Input) (t : Witness) : Prop :=
  0 < t.2.2 ∧ L (val t.1 - val c) < v r ∧
  K * upper M (val t.1) t.2.1 t.2.2 < abs (|(val t.1).im| - height p) ^ m
lemma rh : R height := (rn .fst).div (rn .snd)
lemma checkP (c : G) (r : Q) (m K M : ℕ) :
    PrimrecPred fun x : Input × Witness => check c r m K M x.1 x.2 := by
  have hw : Primrec fun x : Input × Witness => x.2.1 := Primrec.fst.comp .snd
  have hn : Primrec fun x : Input × Witness => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp .snd)
  have hk : Primrec fun x : Input × Witness => x.2.2.2 := Primrec.snd.comp (Primrec.snd.comp .snd)
  exact (Primrec.nat_lt.comp (.const 0) hk).and
    ((((cv hw).sub (cv (.const c))).l.lt ⟨_,Primrec.const r,fun _ => rfl⟩).and
      (((rc K).mul (rupp M (cv hw) hn hk)).lt
      ((((cv hw).2.abs.sub (rh.comp .fst)).abs).pow (.const m))))

lemma run [Inhabited B] (P D : Input × B → Prop) (hp : PrimrecPred P) (hd : PrimrecPred D)
    (x : ℝ) (total : ∀ p, ∃ t, P (p,t))
    (sound : ∀ p t, P (p,t) → (D (p,t) ↔ x ≤ height p)) :
    ComputablePred (fun p => x ≤ height p) := by
  classical
  let T (n : ℕ) := (Encodable.decode (α := B) n).getD default
  have ht : Primrec T := Primrec.option_getD.comp Primrec.decode (.const default)
  have ex (p : Input) : ∃ n, P (p,T n) := by
    obtain ⟨t,h⟩ := total p
    exact ⟨Encodable.encode t,by simpa [T] using h⟩
  have hf := Computable.find (P := fun p n => P (p,T n))
    (hp.comp (Primrec.fst.pair (ht.comp .snd))).computablePred ex
  have H := hd.decide.to_comp.comp (Computable.id.pair (ht.to_comp.comp hf))
  apply ComputablePred.of_eq (p := fun p => D (p,T (Nat.find (ex p))))
  · exact Computable.computablePred H
  exact fun p => sound _ _ (Nat.find_spec (ex p))

lemma bound_exists (B : ℝ) : ∃ M : ℕ, Bound B M := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) (4*(B+3)+3)).exists_bound_of_continuousOn
    differentiable_riemannZeta₁.continuous.continuousOn
  obtain ⟨M, hM⟩ := exists_nat_ge C
  exact ⟨M, fun w hw => (hC w (by simpa using hw)).trans hM⟩

lemma zeroCut (z0 : ℂ) (hz : riemannZeta₁ z0 = 0) (hirr : ∀ p : Input, |z0.im| ≠ height p) :
    ComputablePred (fun p => |z0.im| ≤ height p) := by
  classical
  obtain ⟨m, K, hK, hloc⟩ := local_est z0
  have hm : m ≠ 0 := by
    intro h0
    have := hloc.self_of_nhds
    simp [h0, hz] at this
    exact absurd this (by norm_num)
  have hB : ∀ᶠ w in 𝓝 z0, ‖w‖ ≤ ‖z0‖ + 1 := by
    have : ContinuousAt (fun w : ℂ => ‖w‖) z0 := continuous_norm.continuousAt
    filter_upwards [this.eventually (gt_mem_nhds (show ‖z0‖ < ‖z0‖ + 1 by linarith))] with w hw
      using hw.le
  obtain ⟨c, r, hc, hcr⟩ := box (hloc.and hB)
  obtain ⟨M, hM⟩ := bound_exists (‖z0‖ + 1)
  have hKpos : (0:ℝ) < K := by exact_mod_cast hK
  refine run (B := Witness) (fun x => check c r m K M x.1 x.2)
    (fun x => |(val x.2.1).im| < height x.1) (checkP c r m K M)
    ((cv (Primrec.fst.comp Primrec.snd)).2.abs.lt (rh.comp .fst)) |z0.im| ?_ ?_
  · intro p
    have hδ : 0 < |(|z0.im| - height p)| := abs_pos.mpr (sub_ne_zero.mpr (hirr p))
    set δ := |(|z0.im| - height p)|
    have hε : (0:ℝ) < (δ/2)^m / 2 := by positivity
    have h1 : ∀ᶠ w in 𝓝 z0, L (w - val c) < v r := by
      have : ContinuousAt (fun w => L (w - val c)) z0 := by unfold L; fun_prop
      exact this.eventually (gt_mem_nhds hc)
    have h2 : ∀ᶠ w in 𝓝 z0, δ/2 < |(|w.im| - height p)| := by
      have : ContinuousAt (fun w : ℂ => |(|w.im| - height p)|) z0 := by fun_prop
      exact this.eventually (lt_mem_nhds (by linarith))
    have h3 : ∀ᶠ w in 𝓝 z0, (K:ℝ) * (2 * ‖riemannZeta₁ w‖) < (δ/2)^m / 2 := by
      have : ContinuousAt (fun w : ℂ => (K:ℝ) * (2 * ‖riemannZeta₁ w‖)) z0 :=
        (continuousAt_const.mul (continuousAt_const.mul
          differentiable_riemannZeta₁.continuous.continuousAt.norm))
      exact this.eventually (gt_mem_nhds (by simpa [hz] using hε))
    obtain ⟨q, hq1, hq2, hq3⟩ := nearG (h1.and (h2.and h3))
    obtain ⟨n, k, hk, he⟩ := smallErr M (val q) (show 0 < (δ/2)^m / 2 / (3*K) by positivity)
    refine ⟨(q, n, k), hk, hq1, ?_⟩
    have hPw := hcr _ hq1
    have hc2 := (certify hM hPw.2 n k hk).2
    have h4 : (δ/2)^m < |(|(val q).im| - height p)| ^ m := pow_lt_pow_left₀ hq2 (by positivity) hm
    rw [lt_div_iff₀ (by positivity)] at he
    show (K:ℝ) * upper M (val q) n k < _
    nlinarith
  · rintro p ⟨q, n, k⟩ ⟨hk, hq1, hq3⟩
    have hPw := hcr _ hq1
    have hc1 := (certify hM hPw.2 n k hk).1
    have h4 : ‖val q - z0‖ ^ m < |(|(val q).im| - height p)| ^ m := by
      calc _ ≤ K * ‖riemannZeta₁ (val q)‖ := hPw.1
        _ ≤ K * upper M (val q) n k := by gcongr
        _ < _ := hq3
    have h5 : ‖val q - z0‖ < |(|(val q).im| - height p)| :=
      lt_of_pow_lt_pow_left₀ m (abs_nonneg _) h4
    have h6 : |(|(val q).im| - |z0.im|)| ≤ ‖val q - z0‖ :=
      (abs_abs_sub_abs_le_abs_sub _ _).trans (by simpa using abs_im_le_norm (val q - z0))
    have h7 := lt_of_le_of_lt h6 h5
    rw [abs_lt] at h7
    show |(val q).im| < height p ↔ _
    constructor
    · intro hl
      rw [abs_of_neg (sub_neg.mpr hl)] at h7
      linarith [h7.1]
    · intro hx
      by_contra hl
      push_neg at hl
      rw [abs_of_nonneg (sub_nonneg.mpr hl)] at h7
      linarith [h7.2]

lemma finiteZeros (s : Set ℂ) (hK : IsCompact s) : {z ∈ s | riemannZeta₁ z = 0}.Finite := by
  have hU : ∀ y : ℂ, {w : ℂ | w ≠ y → riemannZeta₁ w ≠ 0} ∈ 𝓝 y := by
    intro y
    have ha := differentiable_riemannZeta₁.analyticAt y
    rcases ha.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd h (notEv y)
    · exact eventually_nhdsWithin_iff.mp h
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun y => {w : ℂ | w ≠ y → riemannZeta₁ w ≠ 0})
    (fun y _ => hU y)
  refine t.finite_toSet.subset ?_
  rintro z ⟨hzK, hz0⟩
  obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.mp (ht hzK)
  by_contra hne
  exact (hzy (fun e => hne (e ▸ hy))) hz0

def S : Set ℂ := {z | 0 < z.re ∧ z.re < 1 ∧ z.re ≠ 1/2 ∧ riemannZeta z = 0}
lemma least (h : S.Nonempty) : ∃ z ∈ S, ∀ w ∈ S, |z.im| ≤ |w.im| := by
  obtain ⟨z1, hz1⟩ := h
  let F := {z ∈ S | |z.im| ≤ |z1.im|}
  have hF : F.Finite := by
    refine (finiteZeros (Metric.closedBall 0 (1 + |z1.im|)) (isCompact_closedBall _ _)).subset ?_
    rintro z ⟨⟨h1, h2, h3, h4⟩, h5⟩
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      refine (lbound z).1.trans ?_
      unfold L
      rw [abs_of_pos h1]
      linarith
    · rw [reg (by intro e; rw [e] at h2; simp at h2), h4, mul_zero]
  obtain ⟨z, hzF, hz⟩ := Set.exists_min_image F (fun z => |z.im|) hF ⟨z1, hz1, le_rfl⟩
  refine ⟨z, hzF.1, fun w hw => ?_⟩
  by_cases hw' : |w.im| ≤ |z1.im|
  · exact hz w ⟨hw, hw'⟩
  · exact hzF.2.trans (le_of_not_ge hw')

end
end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_393231.main := by
  classical
  have hP : PrimrecPred (fun p : Input => 0 < p.1 ∧ 0 < p.2) :=
    (Primrec.nat_lt.comp (.const 0) .fst).and (Primrec.nat_lt.comp (.const 0) .snd)
  by_cases hex : S.Nonempty
  · obtain ⟨z0, hz0S, hmin⟩ := least hex
    have key : ∀ p, HasOffLineZeroUpTo p ↔ 0 < p.1 ∧ 0 < p.2 ∧ |z0.im| ≤ height p := by
      intro p
      constructor
      · rintro ⟨h1, h2, z, a, b, c, d, e⟩
        exact ⟨h1, h2, (hmin z ⟨a, b, d, e⟩).trans c⟩
      · rintro ⟨h1, h2, h3⟩
        exact ⟨h1, h2, z0, hz0S.1, hz0S.2.1, h3, hz0S.2.2.1, hz0S.2.2.2⟩
    by_cases hrat : ∃ a b : ℕ, 0 < b ∧ |z0.im| = a / b
    · obtain ⟨a, b, hb, hx⟩ := hrat
      refine ComputablePred.of_eq (p := fun p : Input => (0 < p.1 ∧ 0 < p.2) ∧ a * p.2 ≤ p.1 * b)
        ?_ ?_
      · exact (hP.and (Primrec.nat_le.comp (Primrec.nat_mul.comp (.const a) .snd)
          (Primrec.nat_mul.comp .fst (.const b)))).computablePred
      · intro p
        rw [key, hx, height, and_assoc]
        refine and_congr_right fun _ => and_congr_right fun h2 => ?_
        rw [div_le_div_iff₀ (by exact_mod_cast hb) (by exact_mod_cast h2)]
        constructor <;> intro h <;> exact_mod_cast h
    · have hirr : ∀ p : Input, |z0.im| ≠ height p := by
        intro p e
        apply hrat
        by_cases h2 : p.2 = 0
        · exact ⟨0, 1, one_pos, by simp [e, height, h2]⟩
        · exact ⟨p.1, p.2, Nat.pos_of_ne_zero h2, e⟩
      have hz : riemannZeta₁ z0 = 0 := by
        rw [reg (by intro e; have := hz0S.2.1; rw [e] at this; simp at this), hz0S.2.2.2, mul_zero]
      obtain ⟨f, hf, hfe⟩ := ComputablePred.computable_iff.mp (zeroCut z0 hz hirr)
      refine ComputablePred.computable_iff.mpr
        ⟨fun p => decide (0 < p.1 ∧ 0 < p.2) && f p, Primrec.and.to_comp.comp hP.decide.to_comp hf, ?_⟩
      funext p
      have := congrFun hfe p
      simp only [eq_iff_iff] at this
      rw [key, this]
      simp [and_assoc]
  · refine ComputablePred.of_eq (p := fun _ : Input => 0 < 0)
      (Primrec.nat_lt.comp (Primrec.const 0) (Primrec.const 0)).computablePred ?_
    intro p
    simp only [lt_irrefl, false_iff]
    rintro ⟨-, -, z, a, b, -, d, e⟩
    exact hex ⟨z, a, b, d, e⟩
