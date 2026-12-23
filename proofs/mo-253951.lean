import OMAStatements.S_mo_253951
import Mathlib

open OMA.S_mo_253951 Finset Polynomial
open scoped Classical
noncomputable section
/- Treat the four integers as a pair of Gaussian integers. Homogeneity
   and simultaneous rotation reduce the equation to a plane curve in
   the ratio, using two charts so that the ratio has norm at most one.

   At denominator scale H, distinct ratios are separated by 1/H².
   We show that the curve meets O(H²) squares of that mesh by induction
   on the vertical degree, using Rolle's theorem inside each square.
   For each ratio the denominators are separated by H/2, so at most
   O((R/H)²) points lie over it. Summing the dyadic scales gives the
   asserted bound, with the logarithmic loss absorbed by R^ε. -/

private abbrev BP := Polynomial (Polynomial ℝ)
private def vert (P : BP) (x : ℝ) := P.map (evalRingHom x)
private def hor (P : BP) (y : ℝ) := P.eval (C y)
private def ev (P : BP) (x y : ℝ) := (vert P x).eval y
private lemma swapE (P : BP) (x y : ℝ) : ev P x y = (hor P y).eval x := by
  simpa [ev,vert,hor] using (eval_map_apply (p := P) (evalRingHom x) (C y))

private lemma hdeg (P : BP) : ∃ d, ∀ y, (hor P y).natDegree ≤ d := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨m,h⟩ := hp
    obtain ⟨n,g⟩ := hq
    refine ⟨max m n,fun y => ?_⟩
    unfold hor
    rw [eval_add]
    exact (natDegree_add_le _ _).trans (max_le_max (h y) (g y))
  | monomial n a =>
    refine ⟨a.natDegree,fun y => ?_⟩
    unfold hor
    rw [eval_monomial, ← map_pow]
    exact natDegree_mul_le.trans (by simp)

private lemma witness (P : BP) (h : P ≠ 0) : ∃ x y, ev P x y ≠ 0 := by
  by_contra! hn
  apply h
  have hz (x : ℝ) : vert P x = 0 := Polynomial.funext fun y => by
    rw [eval_zero]; exact hn x y
  apply Polynomial.ext
  intro n
  apply Polynomial.funext
  intro x
  have he := congrArg (fun p : Polynomial ℝ => p.coeff n) (hz x)
  simpa [vert] using he

-- Count the boxes hit along a family of parallel lines. A line on which
-- the restriction vanishes identically must intersect a fixed transversal
-- in a root, so only boundedly many such lines occur.
private lemma lines (F : ℝ → Polynomial ℝ) (G : Polynomial ℝ) (D : ℕ)
    (hG : G ≠ 0) (hF : ∀ x, (F x).natDegree ≤ D)
    (hz : ∀ x, F x = 0 → G.eval x = 0)
    (B : Finset ℤ) (a : ℤ → ℝ) (ha : Function.Injective a) (idx : ℝ → ℤ)
    (pair : ℤ → ℤ → ℤ × ℤ) :
    ∃ S : Finset (ℤ × ℤ), S.card ≤ (G.natDegree + D)*B.card ∧
      ∀ i ∈ B, ∀ y : ℝ, idx y ∈ B → (F (a i)).eval y = 0 → pair i (idx y) ∈ S := by
  let E := B.filter fun i => F (a i) = 0
  have hE : E.card ≤ G.natDegree := by
    apply le_trans _ ((Multiset.toFinset_card_le _).trans G.card_roots')
    exact card_le_card_of_injOn a (fun i hi => Multiset.mem_toFinset.mpr
      ((mem_roots hG).mpr (hz _ (mem_filter.mp hi).2))) ha.injOn
  let S := (E ×ˢ B).image (fun p => pair p.1 p.2)
  let T := B.biUnion fun i => (F (a i)).roots.toFinset.image fun y => pair i (idx y)
  refine ⟨S ∪ T, (card_union_le _ _).trans ?_, ?_⟩
  · rw [add_mul,mul_comm D]
    apply Nat.add_le_add
    · refine card_image_le.trans ?_
      rw [card_product]
      exact Nat.mul_le_mul_right _ hE
    · refine card_biUnion_le.trans ?_
      rw [← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun i _ => card_image_le.trans ((Multiset.toFinset_card_le _).trans
        ((card_roots' _).trans (hF _)))
  intro i hi y hy h
  apply mem_union.mpr
  by_cases he : F (a i) = 0
  · exact Or.inl (mem_image.mpr ⟨(i,idx y),mem_product.mpr ⟨mem_filter.mpr ⟨hi,he⟩,hy⟩,rfl⟩)
  · exact Or.inr (mem_biUnion.mpr ⟨i,hi,mem_image.mpr ⟨y,
      Multiset.mem_toFinset.mpr ((mem_roots he).mpr h),rfl⟩⟩)

private lemma edgeSign {f : ℝ → ℝ} {a b : ℝ} (h : a ≤ b) (hf : Continuous f)
    (hn : ∀ x ∈ Set.Icc a b, f x ≠ 0) : 0 < f a * f b := by
  by_contra! hk
  have he : (0 : ℝ) ∈ Set.uIcc (f a) (f b) := by
    rw [Set.mem_uIcc]
    rcases le_total (f a) 0 with l|l
    · exact Or.inl ⟨l,by by_contra! e; nlinarith [mul_pos_of_neg_of_neg (lt_of_le_of_ne l (hn a ⟨le_rfl,h⟩)) e]⟩
    · exact Or.inr ⟨by by_contra! e; nlinarith [mul_pos (lt_of_le_of_ne l (hn a ⟨le_rfl,h⟩).symm) e],l⟩
  obtain ⟨x,hx,hx'⟩ := intermediate_value_uIcc hf.continuousOn he
  rw [Set.uIcc_of_le h] at hx
  exact hn x hx hx'

private lemma rolleAux (P : Polynomial ℝ) (a b t : ℝ) (ha : a < t) (hb : t < b)
    (ht : P.eval t = 0) (hs : 0 < P.eval a * P.eval b) :
    ∃ z ∈ Set.Ioo a b, P.derivative.eval z = 0 := by
  have aux (u v : ℝ) (hu : u < v) (he : P.eval u = P.eval v) (h1 : a ≤ u) (h2 : v ≤ b) :
      ∃ z ∈ Set.Ioo a b, P.derivative.eval z = 0 := by
    obtain ⟨z,hz,hz'⟩ := exists_deriv_eq_zero hu P.continuousOn he
    rw [P.deriv] at hz'
    exact ⟨z,⟨h1.trans_lt hz.1,hz.2.trans_le h2⟩,hz'⟩
  rcases lt_or_ge (P.eval a) (P.eval b) with h|h
  · by_cases h0 : 0 ≤ P.eval a
    · obtain ⟨v,hv,e⟩ := intermediate_value_Icc hb.le P.continuousOn
        (show P.eval a ∈ Set.Icc (P.eval t) (P.eval b) from ⟨by linarith,h.le⟩)
      exact aux a v (ha.trans_le hv.1) e.symm le_rfl hv.2
    · have hneg : P.eval b ≤ 0 := by by_contra! e; nlinarith [mul_neg_of_neg_of_pos (not_le.mp h0) e]
      obtain ⟨u,hu,e⟩ := intermediate_value_Icc ha.le P.continuousOn
        (show P.eval b ∈ Set.Icc (P.eval a) (P.eval t) from ⟨h.le,by linarith⟩)
      exact aux u b (hu.2.trans_lt hb) e hu.1 le_rfl
  · by_cases h0 : 0 ≤ P.eval b
    · obtain ⟨u,hu,e⟩ := intermediate_value_Icc' ha.le P.continuousOn
        (show P.eval b ∈ Set.Icc (P.eval t) (P.eval a) from ⟨by linarith,h⟩)
      exact aux u b (hu.2.trans_lt hb) e hu.1 le_rfl
    · have hneg : P.eval a ≤ 0 := by by_contra! e; nlinarith [mul_neg_of_pos_of_neg e (not_le.mp h0)]
      obtain ⟨v,hv,e⟩ := intermediate_value_Icc' hb.le P.continuousOn
        (show P.eval a ∈ Set.Icc (P.eval b) (P.eval t) from ⟨h,by linarith⟩)
      exact aux a v (ha.trans_le hv.1) e.symm le_rfl hv.2

private def idx (L x : ℝ) : ℤ := ⌊L*x⌋
private lemma ix {L : ℝ} (hL : 0 < L) (x : ℝ) (i : ℤ) :
    idx L x = i ↔ i/L ≤ x ∧ x < (i+1:ℝ)/L := by
  rw [idx,Int.floor_eq_iff,div_le_iff₀ hL,lt_div_iff₀ hL,mul_comm L]

private def Cover (P : BP) : Prop := ∃ D : ℕ, ∀ (L : ℝ), 0 < L → ∀ B : Finset ℤ,
  ∃ S : Finset (ℤ × ℤ), S.card ≤ D*B.card ∧
    ∀ x y : ℝ, idx L x ∈ B → idx L y ∈ B → ev P x y = 0 → (idx L x,idx L y) ∈ S

private lemma cover (P : BP) (hp : P ≠ 0) : Cover P := by
  have ih : ∃ d : ℕ, ∀ L : ℝ, 0 < L → ∀ B : Finset ℤ,
      ∃ S : Finset (ℤ × ℤ), S.card ≤ d*B.card ∧ (P.derivative ≠ 0 →
        ∀ x y : ℝ, idx L x ∈ B → idx L y ∈ B →
        ev P.derivative x y = 0 → (idx L x,idx L y) ∈ S) := by
    by_cases e : P.derivative = 0
    · exact ⟨0,fun _ _ _ => ⟨∅,by simp,fun h => (h e).elim⟩⟩
    · obtain ⟨d,g⟩ := cover P.derivative e
      refine ⟨d, fun L hL B => ?_⟩
      obtain ⟨S,hS,gS⟩ := g L hL B
      exact ⟨S,hS,fun _ => gS⟩
  obtain ⟨d,ih⟩ := ih
  obtain ⟨m,hm⟩ := hdeg P
  obtain ⟨u,v,hu⟩ := witness P hp
  have hv : vert P u ≠ 0 := fun h => hu (by rw [ev,h,eval_zero])
  have hh : hor P v ≠ 0 := fun h => hu (by rw [swapE,h,eval_zero])
  let r := (vert P u).natDegree + m
  let s := (hor P v).natDegree + P.natDegree
  refine ⟨r+r+s+d,fun L hL B => ?_⟩
  let l := fun i : ℤ => (i:ℝ)/L
  let t := fun i : ℤ => (i+1:ℝ)/L
  have hl : Function.Injective l := by
    intro i j h
    exact_mod_cast (div_left_inj' hL.ne').mp h
  have ht : Function.Injective t := by
    intro i j h
    have h' : (i:ℝ)+1 = (j:ℝ)+1 := (div_left_inj' hL.ne').mp h
    exact_mod_cast add_right_cancel h'
  have hhor : ∀ y, hor P y = 0 → (vert P u).eval y = 0 :=
    fun y h => show ev P u y = 0 by rw [swapE,h,eval_zero]
  have hver : ∀ x, vert P x = 0 → (hor P v).eval x = 0 :=
    fun x h => by rw [← swapE,ev,h,eval_zero]
  obtain ⟨A,hA,gA⟩ := lines _ _ _ hv hm hhor B l hl (idx L) (fun j i => (i,j))
  obtain ⟨C',hC,gC⟩ := lines _ _ _ hv hm hhor B t ht (idx L) (fun j i => (i,j))
  obtain ⟨E,hE,gE⟩ := lines (vert P) _ P.natDegree hh (fun _ => natDegree_map_le)
    hver B l hl (idx L) Prod.mk
  obtain ⟨F,hF,gF⟩ := ih L hL B
  refine ⟨A ∪ C' ∪ E ∪ F, ?_, ?_⟩
  · simp only [add_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hA hC)) hE)) hF)
  intro x y hi hj hxy
  let i := idx L x
  let j := idx L y
  have hx : l i ≤ x ∧ x < t i := (ix hL x i).mp rfl
  have hy : l j ≤ y ∧ y < t j := (ix hL y j).mp rfl
  change (i,j) ∈ _
  simp only [mem_union]
  by_contra! hn
  obtain ⟨⟨⟨na,nc⟩,ne⟩,nf⟩ := hn
  have low : ∀ z ∈ Set.Icc (l i) x, (hor P (l j)).eval z ≠ 0 := by
    intro z hz h
    have he : idx L z = i := (ix hL z i).mpr ⟨hz.1,hz.2.trans_lt hx.2⟩
    exact na (by simpa only [he] using gA j hj z (he.symm ▸ hi) h)
  have high : ∀ z ∈ Set.Icc (l i) x, (hor P (t j)).eval z ≠ 0 := by
    intro z hz h
    have he : idx L z = i := (ix hL z i).mpr ⟨hz.1,hz.2.trans_lt hx.2⟩
    exact nc (by simpa only [he] using gC j hj z (he.symm ▸ hi) h)
  have left : ∀ z ∈ Set.Icc (l j) (t j), (vert P (l i)).eval z ≠ 0 := by
    intro z hz h
    rcases hz.2.eq_or_lt with e|e
    · subst z
      exact high _ ⟨le_rfl,hx.1⟩ ((swapE P _ _).symm.trans h)
    have he : idx L z = j := (ix hL z j).mpr ⟨hz.1,e⟩
    exact ne (by simpa only [he] using gE i hi z (he.symm ▸ hj) h)
  have ha := edgeSign hx.1 (hor P (l j)).continuous low
  have hc := edgeSign hx.1 (hor P (t j)).continuous high
  have he := edgeSign (hy.1.trans hy.2.le) (vert P (l i)).continuous left
  rw [← swapE,← swapE,ev,ev] at ha hc
  have hs : 0 < (vert P x).eval (l j) * (vert P x).eval (t j) := by
    apply pos_of_mul_pos_right _ he.le
    nlinarith only [mul_pos ha hc]
  have ly : l j < y := hy.1.lt_of_ne fun e => by
    apply low x ⟨hx.1,le_rfl⟩
    rw [← swapE,e,hxy]
  obtain ⟨z,hz,hz'⟩ := rolleAux (vert P x) _ _ _ ly hy.2 hxy hs
  have hd : derivative P ≠ 0 := by
    intro hd
    have hc' := eq_C_of_natDegree_eq_zero (derivative_eq_zero.mp hd)
    apply low x ⟨hx.1,le_rfl⟩
    rw [← swapE]
    rw [hc'] at hxy ⊢; simpa [ev,vert] using hxy
  have hzi := (ix hL z j).mpr ⟨hz.1.le,hz.2⟩
  apply nf
  have hzz : ev P.derivative x z = 0 := by
    unfold vert at hz'
    rw [derivative_map] at hz'
    exact hz'
  simpa only [hzi] using gF hd x z hi (hzi.symm ▸ hj) hzz
termination_by P.natDegree
decreasing_by exact natDegree_derivative_lt (mt derivative_eq_zero.mpr e)

private def cell (L : ℝ) (z : ℂ) := (idx L z.re, idx L z.im)
private lemma closeCell {L : ℝ} (hl : 0 < L) {z w : ℂ} (he : cell L z = cell L w) :
    L * ‖z-w‖ < 2 := by
  have aux (x y : ℝ) (e : idx L x = idx L y) : L * |x-y| < 1 := by
    rw [← abs_of_pos hl, ← abs_mul, abs_lt]
    have h1 := Int.floor_le (L*x)
    have h2 := Int.lt_floor_add_one (L*x)
    unfold idx at e
    rw [e] at h1 h2
    constructor <;> linarith [Int.floor_le (L*y), Int.lt_floor_add_one (L*y)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Complex.norm_le_abs_re_add_abs_im _) hl.le)
  rw [Complex.sub_re,Complex.sub_im,mul_add]
  linarith [aux z.re w.re (congrArg Prod.fst he),aux z.im w.im (congrArg Prod.snd he)]

private lemma box (L R : ℝ) (hl : 0 < L) (h : 1 ≤ L*R) :
    ∃ B : Finset ℤ, (B.card : ℝ) ≤ 5*(L*R) ∧
      ∀ z : ℂ, ‖z‖ ≤ R → idx L z.re ∈ B ∧ idx L z.im ∈ B := by
  let N := ⌈L*R⌉₊
  let B := Icc (-(N:ℤ)) (N:ℤ)
  have aux (x : ℝ) (hx : |x| ≤ R) : idx L x ∈ B := by
    have he : |L*x| ≤ (N:ℝ) := by
      rw [abs_mul,abs_of_pos hl]
      exact (mul_le_mul_of_nonneg_left hx hl.le).trans (Nat.le_ceil _)
    obtain ⟨l,u⟩ := abs_le.mp he
    apply mem_Icc.mpr
    exact ⟨Int.le_floor.mpr (by push_cast; exact l), by
      simpa [idx] using Int.floor_mono u⟩
  refine ⟨B,?_,fun z hz => ⟨aux _ ((Complex.abs_re_le_norm z).trans hz),
    aux _ ((Complex.abs_im_le_norm z).trans hz)⟩⟩
  have e : B.card = 2*N+1 := by unfold B; rw [Int.card_Icc]; omega
  rw [e]
  push_cast
  have : (N:ℝ) < L*R+1 := Nat.ceil_lt_add_one (by linarith)
  linarith

open GaussianInt
private abbrev W := GaussianInt × GaussianInt
private def frac (p : W) : ℂ := (p.2:ℂ)/(p.1:ℂ)
private def HasDen (H : ℝ) (z : ℂ) := ∃ a b : GaussianInt, (a:ℂ) ≠ 0 ∧ ‖(a:ℂ)‖ ≤ H ∧
  (b:ℂ) = z * (a:ℂ)

private lemma unitG {a : GaussianInt} (ha : (a:ℂ) ≠ 0) : 1 ≤ ‖(a:ℂ)‖ := by
  have h := GaussianInt.norm_pos.mpr (mt toComplex_eq_zero.mpr ha)
  have h' : (1:ℝ) ≤ (a.norm : ℝ) := by exact_mod_cast (show 1 ≤ a.norm by omega)
  rw [intCast_real_norm,Complex.normSq_eq_norm_sq] at h'
  nlinarith [norm_nonneg (a:ℂ)]

private lemma separate {H : ℝ} (hH : 0 < H) {z w : ℂ} (hz : HasDen H z) (hw : HasDen H w)
    (he : cell (2*H^2) z = cell (2*H^2) w) : z = w := by
  obtain ⟨a,b,ha,ha',hb⟩ := hz
  obtain ⟨c,d,hc,hc',hd⟩ := hw
  by_contra hn
  have eq : ((b*c-d*a : GaussianInt):ℂ) = (z-w)*(a:ℂ)*(c:ℂ) := by
    rw [toComplex_sub,toComplex_mul,toComplex_mul,hb,hd]; ring
  have hu := unitG (a := b*c-d*a) (by rw [eq]; exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr hn) ha) hc)
  rw [eq,norm_mul,norm_mul,mul_assoc] at hu
  have hle := mul_le_mul_of_nonneg_left (mul_le_mul ha' hc' (norm_nonneg _) hH.le) (norm_nonneg (z-w))
  nlinarith only [hu,hle,closeCell (by positivity) he]

private def valid (P : BP) (R : ℝ) (p : W) : Prop :=
  (p.1:ℂ) ≠ 0 ∧ ‖(p.1:ℂ)‖ ≤ R ∧ ‖frac p‖ ≤ 1 ∧ ev P (frac p).re (frac p).im = 0

private lemma band {P : BP} (hp : P ≠ 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ R H : ℝ, 1 ≤ H → H ≤ R → ∀ S : Finset W,
    (∀ p ∈ S, valid P R p ∧ HasDen H (frac p) ∧ ¬ HasDen (H/2) (frac p)) →
    (S.card : ℝ) ≤ K*R^2 := by
  obtain ⟨D,hD⟩ := cover P hp
  refine ⟨4000*(D+1:ℝ),by positivity,?_⟩
  intro R H hH hr S hs
  have h0 : 0 < H := by linarith
  have hr0 : 0 < R := by linarith
  let L := 2*H^2
  let M := 4/H
  have hl : 0 < L := by unfold L; positivity
  have hm : 0 < M := by unfold M; positivity
  obtain ⟨A,hA,gA⟩ := box L 1 hl (by unfold L; nlinarith)
  obtain ⟨B,hB,gB⟩ := box M R hm (by unfold M; field_simp; linarith)
  obtain ⟨T,hT,gT⟩ := hD L hl A
  let F := fun p : W => (cell L (frac p),cell M p.1)
  have hc : S.card ≤ (T ×ˢ (B ×ˢ B)).card := by
    apply card_le_card_of_injOn F
    · intro p h
      obtain ⟨⟨_,hb,hz,he⟩,_⟩ := hs p h
      exact mem_product.mpr ⟨gT _ _ (gA _ hz).1 (gA _ hz).2 he,mem_product.mpr (gB _ hb)⟩
    intro p h q k he
    obtain ⟨⟨ha,_⟩,hz,hn⟩ := hs p h
    obtain ⟨⟨hb,_⟩,hw,_⟩ := hs q k
    have eq : frac p = frac q := separate h0 hz hw (congrArg Prod.fst he)
    have ep : (p.2:ℂ) = frac p * (p.1:ℂ) := (div_mul_cancel₀ _ ha).symm
    have eq' : (q.2:ℂ) = frac p * (q.1:ℂ) := by rw [eq]; exact (div_mul_cancel₀ _ hb).symm
    have ef : (p.1:ℂ) = (q.1:ℂ) := by
      by_contra hn'
      apply hn
      refine ⟨p.1-q.1,p.2-q.2,?_,?_,?_⟩
      · rw [toComplex_sub]; exact sub_ne_zero.mpr hn'
      · rw [toComplex_sub]
        have hh := closeCell hm (z := p.1) (w := q.1) (congrArg Prod.snd he)
        unfold M at hh
        field_simp at hh
        linarith
      · rw [toComplex_sub,toComplex_sub,ep,eq',mul_sub]
    exact Prod.ext (toComplex_inj.mp ef) (toComplex_inj.mp (by rw [ep,eq',ef]))
  rw [card_product,card_product] at hc
  have hcr : (S.card:ℝ) ≤ (T.card:ℝ)*(B.card*B.card:ℝ) := by exact_mod_cast hc
  have ht : (T.card:ℝ) ≤ (D:ℝ)*A.card := by exact_mod_cast hT
  calc
    _ ≤ (D:ℝ)*(5*(L*1)) * ((5*(M*R))*(5*(M*R))) := by
      apply hcr.trans
      apply mul_le_mul (ht.trans (by gcongr)) _ (by positivity) (by positivity)
      gcongr
    _ = 4000*(D:ℝ)*R^2 := by unfold L M; field_simp; ring
    _ ≤ _ := by gcongr; linarith

private lemma chartCount {P : BP} (hp : P ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ S : Finset W,
      (∀ p ∈ S, valid P R p) → (S.card : ℝ) ≤ C * R^(2+ε) := by
  obtain ⟨K,hk,hband⟩ := band hp
  have h2 : 1 < (2:ℝ)^ε := Real.one_lt_rpow (by norm_num) hε
  let c := K * 2^ε / (2^ε-1)
  have h2' : 0 < (2:ℝ)^ε - 1 := by linarith
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,fun R hR S hS => ?_⟩
  have hR0 : 0 < R := by linarith
  have aux (n : ℕ) (H : ℝ) (hH : 0 < H) (hle : H ≤ R) (hn : H < n)
      (T : Finset W) (ht : ∀ p ∈ T, valid P R p ∧ HasDen H (frac p)) :
      (T.card : ℝ) ≤ c * R^2 * H^ε := by
    induction n generalizing H T with
    | zero => simp at hn; linarith
    | succ n ih =>
      rcases lt_or_ge H 1 with h|h
      · have he : T = ∅ := eq_empty_iff_forall_notMem.mpr (by
          intro p hp'
          obtain ⟨a,b,ha,hb,_⟩ := (ht p hp').2
          exact h.not_ge ((unitG ha).trans hb))
        rw [he,card_empty,Nat.cast_zero]
        positivity
      push_cast at hn
      have hn' : (1:ℝ) ≤ n := by
        have hn0 : 0 < (n:ℝ) := by linarith
        exact_mod_cast (show 1 ≤ n from Nat.pos_of_ne_zero (by intro e; simp [e] at hn0))
      let g := fun p : W => HasDen (H/2) (frac p)
      have hu := ih (H/2) (by positivity) (by linarith) (by linarith)
        (T.filter g) (fun p h => ⟨(ht p (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)
      have hv := hband R H h hle (T.filter fun p => ¬g p) (by
        intro p h
        obtain ⟨h1,h2⟩ := mem_filter.mp h
        exact ⟨(ht p h1).1,(ht p h1).2,h2⟩)
      rw [← card_filter_add_card_filter_not (s := T) g, Nat.cast_add]
      apply (add_le_add hu hv).trans
      rw [Real.div_rpow hH.le (by norm_num)]
      have hg : 1 ≤ H^ε := Real.one_le_rpow h hε.le
      calc
        _ ≤ c*R^2*(H^ε/2^ε) + K*R^2*H^ε := by exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hg)
        _ = c*R^2*H^ε := by unfold c; field_simp; ring
  obtain ⟨n,hn⟩ := exists_nat_gt R
  rw [Real.rpow_add hR0,Real.rpow_two,← mul_assoc]
  refine aux n R hR0 le_rfl hn S fun p h => ⟨hS p h,p.1,p.2,(hS p h).1,(hS p h).2.1,?_⟩
  exact (div_mul_cancel₀ _ (hS p h).1).symm

private abbrev MP := MvPolynomial (Fin 4) ℝ
private abbrev IP := MvPolynomial (Fin 4) ℤ
private def liftP (f : IP) : MP := f.map (Int.castRingHom ℝ)
private def vec (s : Bool) (z w : ℂ) : Fin 4 → ℝ :=
  if s then ![w.re,w.im,z.re,z.im] else ![z.re,z.im,w.re,w.im]
private def chart (s : Bool) (f : MP) : BP :=
  MvPolynomial.eval₂Hom (C.comp C)
    (if s then ![C X,X,1,0] else ![1,0,C X,X]) f

private lemma chartEv (s : Bool) (f : MP) (z : ℂ) :
    ev (chart s f) z.re z.im = MvPolynomial.eval (vec s 1 z) f := by
  rw [swapE]
  let e := (evalRingHom z.re).comp (evalRingHom (C z.im))
  let ψ : Fin 4 → BP := if s then ![C X,X,1,0] else ![1,0,C X,X]
  have he : e.comp (MvPolynomial.eval₂Hom (C.comp C) ψ) = MvPolynomial.eval (vec s 1 z) := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [e]
    · intro i
      cases s <;> fin_cases i <;> simp [e, ψ, vec, MvPolynomial.eval₂Hom]
  exact DFunLike.congr_fun he f

private lemma scale {f : MP} {k : ℕ} (h : f.IsHomogeneous k) (r : ℝ) (v : Fin 4 → ℝ) :
    MvPolynomial.eval (fun i => r*v i) f = r^k * MvPolynomial.eval v f := by
  rw [MvPolynomial.eval_eq,MvPolynomial.eval_eq,Finset.mul_sum]
  refine sum_congr rfl fun d hd => ?_
  simp only [mul_pow, prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum, h.degree_eq_sum_deg_support hd]
  ring

private lemma project {f : IP} {k : ℕ} (hk : f.IsHomogeneous k) (hf : IsRotationInvariant f)
    (s : Bool) (a b : ℂ) (ha : a ≠ 0) :
    MvPolynomial.eval (vec s a b) (liftP f) =
      ‖a‖^k * ev (chart s (liftP f)) (b/a).re (b/a).im := by
  have he : vec s a b = fun i => ‖a‖ * rot a.arg (vec s 1 (b/a)) i := by
    have h1 := congrArg Complex.re (mul_div_cancel₀ b ha)
    have h2 := congrArg Complex.im (mul_div_cancel₀ b ha)
    change (a * (b / a)).re = b.re at h1
    change (a * (b / a)).im = b.im at h2
    rw [Complex.mul_re] at h1
    rw [Complex.mul_im] at h2
    have hn := norm_ne_zero_iff.mpr ha
    funext i
    cases s <;> fin_cases i <;> simp [vec,rot,Complex.cos_arg ha,Complex.sin_arg] <;>
      field_simp <;> linarith
  rw [he, chartEv, liftP, scale (hk.map (Int.castRingHom ℝ)) ‖a‖ (rot a.arg (vec s 1 (b/a)))]
  exact congrArg (fun x => ‖a‖^k*x) (hf _ _)

private lemma chartNe {f : IP} (h : f ≠ 0) {k : ℕ} (hk : f.IsHomogeneous k)
    (hf : IsRotationInvariant f) (s : Bool) : chart s (liftP f) ≠ 0 := by
  intro he
  have h0 : liftP f = 0 := by
    apply MvPolynomial.funext_set (fun _ => Set.Ioi (0:ℝ)) (fun _ => Set.Ioi_infinite _)
    intro x hx
    let a : ℂ := ⟨x 0,x 1⟩
    let b : ℂ := ⟨x 2,x 3⟩
    have ha : a ≠ 0 := fun e => (show 0 < x 0 from hx 0 trivial).ne' (congrArg Complex.re e)
    have hb : b ≠ 0 := fun e => (show 0 < x 2 from hx 2 trivial).ne' (congrArg Complex.re e)
    have ht : ∃ z w, z ≠ 0 ∧ x = vec s z w := by
      cases s
      · exact ⟨a,b,ha,by funext i; fin_cases i <;> rfl⟩
      · exact ⟨b,a,hb,by funext i; fin_cases i <;> rfl⟩
    obtain ⟨z,w,hz,hw⟩ := ht
    rw [hw,project hk hf _ _ _ hz,he]
    simp [ev,vert]
  exact h (MvPolynomial.map_injective (Int.castRingHom ℝ) Int.cast_injective
    (h0.trans (map_zero _).symm))

private abbrev Pt := Fin 4 → ℤ
private def xy (s : Bool) (x : Pt) : W :=
  let a : GaussianInt := ⟨x 0,x 1⟩
  let b : GaussianInt := ⟨x 2,x 3⟩
  if s then (b,a) else (a,b)

private lemma recover (s : Bool) (x : Pt) :
    vec s (xy s x).1 (xy s x).2 = fun i => (x i:ℝ) := by
  funext i
  cases s <;> fin_cases i <;> simp [vec,xy]

private lemma xyInj (s : Bool) : Function.Injective (xy s) := by
  intro x y h
  have he := recover s x
  rw [h,recover] at he
  funext i
  exact Int.cast_injective (congrFun he.symm i)

private def region (s : Bool) (x : Pt) : Prop :=
  (↑(xy s x).1:ℂ) ≠ 0 ∧ ‖(↑(xy s x).2:ℂ)‖ ≤ ‖(↑(xy s x).1:ℂ)‖

private lemma regions (x : Pt) : x = 0 ∨ region false x ∨ region true x := by
  let z : ℂ := (xy false x).1
  let w : ℂ := (xy false x).2
  change x = 0 ∨ (z ≠ 0 ∧ ‖w‖ ≤ ‖z‖) ∨ (w ≠ 0 ∧ ‖z‖ ≤ ‖w‖)
  by_cases h : z = 0 ∧ w = 0
  · left
    have he : vec false z w = _ := recover false x
    rw [h.1,h.2] at he
    funext i
    have hi := congrFun he i
    apply Int.cast_injective (α := ℝ)
    change (x i:ℝ) = ((0:ℤ):ℝ)
    rw [Int.cast_zero, ← hi]
    fin_cases i <;> simp [vec]
  right
  rcases le_total ‖w‖ ‖z‖ with l|l
  · left
    exact ⟨fun e => h ⟨e,norm_le_zero_iff.mp (by simpa [e] using l)⟩,l⟩
  · right
    exact ⟨fun e => h ⟨norm_le_zero_iff.mp (by simpa [e] using l),e⟩,l⟩

private lemma asValid {f : IP} {k : ℕ} (hk : f.IsHomogeneous k) (hf : IsRotationInvariant f)
    (s : Bool) (x : Pt) {R : ℝ} (hR : 1 ≤ R) (hx : MvPolynomial.eval x f = 0)
    (hb : ∑ i, (x i:ℝ)^2 ≤ R^2) (hr : region s x) :
    valid (chart s (liftP f)) R (xy s x) := by
  obtain ⟨ha,hl⟩ := hr
  refine ⟨ha, ?_, ?_, ?_⟩
  · have hu : ‖(↑(xy s x).1:ℂ)‖^2 ≤ R^2 := by
      rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
      rw [Fin.sum_univ_four] at hb
      cases s <;> simp [xy] <;> nlinarith [sq_nonneg (x 0:ℝ),sq_nonneg (x 1:ℝ),
        sq_nonneg (x 2:ℝ),sq_nonneg (x 3:ℝ)]
    nlinarith [norm_nonneg (↑(xy s x).1:ℂ)]
  · rw [frac,norm_div,div_le_iff₀ (norm_pos_iff.mpr ha),one_mul]
    exact hl
  · have h := project hk hf s (xy s x).1 (xy s x).2 ha
    rw [recover,liftP,MvPolynomial.eval_map] at h
    erw [← MvPolynomial.eval₂_comp (Int.castRingHom ℝ) x f,
      hx,map_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (norm_ne_zero_iff.mpr ha))

theorem OMA.solution : type_of% @OMA.S_mo_253951.main := by
  rintro f h ⟨k,hk⟩ hf ε hε
  obtain ⟨A,ha,ga⟩ := chartCount (chartNe h hk hf false) hε
  obtain ⟨B,hb,gb⟩ := chartCount (chartNe h hk hf true) hε
  refine ⟨1+A+B,fun R hR => ?_⟩
  let U : Set Pt := {x | MvPolynomial.eval x f = 0 ∧ ∑ i, (x i:ℝ)^2 ≤ R^2}
  have hu : U.Finite := by
    apply (Set.Finite.pi (κ := fun _ : Fin 4 => ℤ)
      (fun _ => Set.finite_Icc (-(⌈R⌉₊:ℤ)) (⌈R⌉₊:ℤ))).subset
    intro x hx i _
    have h1 : (x i:ℝ)^2 ≤ R^2 := (single_le_sum (f := fun j => (x j:ℝ)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans hx.2
    have h2 := Nat.le_ceil R
    have lo : -(⌈R⌉₊:ℝ) ≤ (x i:ℝ) := by nlinarith
    have hi : (x i:ℝ) ≤ (⌈R⌉₊:ℝ) := by nlinarith
    exact Set.mem_Icc.mpr (by exact_mod_cast And.intro lo hi)
  let T := hu.toFinset
  let S := fun s => T.filter (region s)
  have hs (s : Bool) : ∀ p ∈ (S s).image (xy s), valid (chart s (liftP f)) R p := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    obtain ⟨ht,hr⟩ := mem_filter.mp hx
    have hx' : x ∈ U := hu.mem_toFinset.mp ht
    exact asValid hk hf s x hR hx'.1 hx'.2 hr
  have hA := ga R hR _ (hs false)
  have hB := gb R hR _ (hs true)
  rw [card_image_iff.mpr (xyInj false).injOn] at hA
  rw [card_image_iff.mpr (xyInj true).injOn] at hB
  have hsub : T ⊆ {0} ∪ S false ∪ S true := by
    intro x hx
    simp only [mem_union, mem_singleton,S,mem_filter,hx,true_and]
    exact or_assoc.mpr (regions x)
  have hc : T.card ≤ 1 + (S false).card + (S true).card := by
    apply (card_le_card hsub).trans
    apply (card_union_le _ _).trans
    exact Nat.add_le_add_right (by simpa using card_union_le ({0} : Finset Pt) (S false)) _
  have hc' : (T.card:ℝ) ≤ 1 + ((S false).card:ℝ) + ((S true).card:ℝ) := by exact_mod_cast hc
  change (U.ncard:ℝ) ≤ _
  rw [Set.ncard_eq_toFinset_card U hu]
  change (T.card:ℝ) ≤ _
  linarith [Real.one_le_rpow hR (by linarith : 0 ≤ 2+ε)]

end
