import OMAStatements.S_mo_191526

/-!
# Two-intersection families: exact equality parameters and the 21-point obstruction

The 21-point assertion is proved here, not left as a hypothesis. Complement the
family of thirteen-sets to octads, and use the forced replication counts to
sieve a signed count of subsets by even intersection with each octad.
The classical nonexistence result is due to A. R. Calderbank, *The application
of invariant theory to the existence of quasi-symmetric designs*, J. Combin.
Theory A 44 (1987), 94–109, doi:10.1016/0097-3165(87)90062-8.
For 49 points, a sum-of-squares identity forces every point and pair to occur
52 and 13 times respectively. The remaining hypotheses separate the existence
of an ovoid in a (245,52,3,13) strongly regular graph from the incidence
construction of that graph. Neither is used in the 21-point proof.
-/

namespace OMA.R_mo_191526_R1
open OMA.S_mo_191526
open Finset
open scoped symmDiff BigOperators Classical

private lemma cardSD {α : Type} [DecidableEq α] (u v : Finset α) :
    (u ∆ v).card + 2 * (u ∩ v).card = u.card + v.card := by
  have h : Disjoint (u \ v) (v \ u) := by
    rw [Finset.disjoint_left]; simp only [Finset.mem_sdiff]; tauto
  rw [symmDiff_def, Finset.sup_eq_union, Finset.card_union_of_disjoint h]
  have h₁ := Finset.card_sdiff_add_card_inter u v
  have h₂ := Finset.card_sdiff_add_card_inter v u
  rw [Finset.inter_comm v u] at h₂
  omega

private lemma parSD (u v t : (Finset (Fin 21))) :
    ((u ∆ v) ∩ t).card % 2 = ((u ∩ t).card + (v ∩ t).card) % 2 := by
  have h : (u ∆ v) ∩ t = (u ∩ t) ∆ (v ∩ t) := inf_symmDiff_distrib_right _ _ _
  rw [h]
  have he := cardSD (u ∩ t) (v ∩ t)
  omega

/-- Sieve the signed subset count by the orthogonality conditions one block at a time. -/
private lemma octads_no (F : Finset (Finset (Fin 21))) (hs : ∀ B ∈ F, B.card = 8)
    (he : ∀ B ∈ F, ∀ C ∈ F, ((B ∩ C).card % 2 = 0))
    (hd : ∀ W : (Finset (Fin 21)), (∀ B ∈ F, ((W ∩ B).card % 2 = 0)) → W.card % 4 ≤ 1) : False := by
  classical
  let sgn4 (n : ℕ) : ℤ := if n % 4 = 0 then 1 else if n % 4 = 2 then -1 else 0
  let ort (u B : (Finset (Fin 21))) : Prop := (u ∩ B).card % 2 = 0
  have signswitch (u v : (Finset (Fin 21))) (hv : v.card = 8) (ho : (u ∩ v).card % 2 ≠ 0) :
      sgn4 u.card + sgn4 (u ∆ v).card = 0 := by
    have h := cardSD u v
    dsimp only [sgn4]
    split_ifs <;> omega

  have restrictsum (F : Finset (Finset (Fin 21))) (hsize : ∀ B ∈ F, B.card = 8)
      (heven : ∀ B ∈ F, ∀ C ∈ F, ort B C) :
      ∑ W ∈ ((Finset.univ : Finset (Finset (Fin 21))).filter (fun W => ∀ B ∈ F, ort W B)), sgn4 W.card =
      ∑ W : (Finset (Fin 21)), sgn4 W.card := by
    classical
    induction F using Finset.induction_on with
    | empty => simp
    | @insert B F hB ih =>
      let S := (Finset.univ : Finset (Finset (Fin 21))).filter (fun W => ∀ C ∈ F, ort W C)
      let T := S.filter (fun W => ¬ ort W B)
      have hb : B.card = 8 := hsize B (by simp)
      have hBB := heven B (by simp) B (by simp)
      have memT (W : (Finset (Fin 21))) : W ∈ T ↔ (∀ C ∈ F, ort W C) ∧ ¬ ort W B := by simp [T, S]
      have badsum : ∑ W ∈ T, sgn4 W.card = 0 := by
        refine Finset.sum_involution (fun W _ => W ∆ B) ?_ ?_ ?_ ?_
        · intro W hW; exact signswitch W B hb ((memT W).mp hW).2
        · intro W hW hn he
          have hh := signswitch W B hb ((memT W).mp hW).2
          rw [he] at hh; omega
        · intro W hW
          obtain ⟨hall, hbad⟩ := (memT W).mp hW
          apply (memT _).mpr
          constructor
          · intro C hC
            have a := hall C hC
            have b := heven B (by simp) C (by simp [hC])
            dsimp only [ort] at a b ⊢
            rw [parSD]; omega
          · dsimp only [ort] at hbad hBB ⊢
            rw [parSD]; omega
        · intro W hW; exact symmDiff_symmDiff_cancel_right _ _
      have hprev : ∑ W ∈ S, sgn4 W.card = ∑ W : (Finset (Fin 21)), sgn4 W.card :=
        ih (fun C hC => hsize C (by simp [hC]))
          (fun C hC D hD => heven C (by simp [hC]) D (by simp [hD]))
      have hf : (Finset.univ : Finset (Finset (Fin 21))).filter (fun W => ∀ C ∈ insert B F, ort W C) =
        S.filter (fun W => ort W B) := by ext W; simp [S, and_comm]
      rw [hf, ← hprev]
      have hsum := Finset.sum_filter_add_sum_filter_not S (fun W => ort W B) (fun W => sgn4 W.card)
      change (∑ W ∈ S.filter (fun W => ort W B), sgn4 W.card) + (∑ W ∈ T, sgn4 W.card) = _ at hsum
      simpa only [badsum, add_zero] using hsum

  have allsign : (∑ W : (Finset (Fin 21)), sgn4 W.card) = -1024 := by
    change (∑ W ∈ (Finset.univ : Finset (Finset (Fin 21))), sgn4 W.card) = _
    rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card]
    simp only [Finset.card_univ, Fintype.card_fin]
    decide +kernel

  have h := restrictsum F hs he
  rw [allsign] at h
  have g : 0 ≤ ∑ W ∈ ((Finset.univ : Finset (Finset (Fin 21))).filter (fun W => ∀ B ∈ F, ort W B)), sgn4 W.card := by
    apply Finset.sum_nonneg
    intro W hW
    have h' := hd W (Finset.mem_filter.mp hW).2
    dsimp only [sgn4]
    split_ifs <;> omega
  omega
/-- The squared-entry sums of the two incidence Gram matrices coincide by trace cyclicity. -/
private theorem rowgramSq {α β : Type} [Fintype α] [Fintype β] (n : Matrix α β ℤ) :
    (∑ x : β, ∑ y : β, (∑ i : α, n i x * n i y)^2) =
    (∑ i : α, ∑ j : α, (∑ x : β, n i x * n j x)^2) := by
  classical
  let G := n.transpose * n
  let S := n * n.transpose
  have hg x y : G x y = ∑ i : α, n i x * n i y := rfl
  have hs i j : S i j = ∑ x : β, n i x * n j x := rfl
  have gs x y : G x y = G y x := by simp_rw [hg]; simp [mul_comm]
  have ss i j : S i j = S j i := by simp_rw [hs]; simp [mul_comm]
  have gg : (G * G).trace = ∑ x : β, ∑ y : β, (∑ i : α, n i x * n i y)^2 := by
    change (∑ x : β, ∑ y : β, G x y * G y x) = _
    apply Finset.sum_congr rfl; intro x hx
    apply Finset.sum_congr rfl; intro y hy
    rw [← gs x y, hg, pow_two]
  have sss : (S * S).trace = ∑ i : α, ∑ j : α, (∑ x : β, n i x * n j x)^2 := by
    change (∑ i : α, ∑ j : α, S i j * S j i) = _
    apply Finset.sum_congr rfl; intro i hi
    apply Finset.sum_congr rfl; intro j hj
    rw [← ss i j, hs, pow_two]
  rw [← gg, ← sss]
  change ((n.transpose * n) * (n.transpose * n)).trace = ((n * n.transpose) * (n * n.transpose)).trace
  calc
    _ = (n * ((n.transpose * n) * n.transpose)).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    _ = _ := by simp only [Matrix.mul_assoc]

private theorem gramTotal {α β : Type} [Fintype α] [Fintype β] (n : α → β → ℤ) :
    (∑ i : α, ∑ j : α, ∑ x : β, n i x * n j x) = ∑ x : β, (∑ i : α, n i x)^2 := by
  classical
  calc
    _ = ∑ i : α, ∑ x : β, ∑ j : α, n i x * n j x := by
      apply Finset.sum_congr rfl; intro i hi; rw [Finset.sum_comm]
    _ = ∑ x : β, ∑ i : α, ∑ j : α, n i x * n j x := Finset.sum_comm
    _ = _ := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul, pow_two]

/-- The point/pair degree deviations vanish when the variance ratio is strictly too small. -/
private theorem varZero {α : Type} [Fintype α] (d : α → ℤ) (e : α → α → ℤ)
    (v k s : ℤ) (hv : (Fintype.card α : ℤ) = v) (d0 : ∑ x, d x = 0)
    (sym : ∀ x y, e x y = e y x) (row : ∀ x, ∑ y, e x y = k * d x)
    (ratio : ∑ x, ∑ y, (e x y)^2 = s * ∑ x, (d x)^2)
    (neg : v*(v*s-2*k^2)<0) : (∀ x, d x=0) ∧ ∀ x y, e x y=0 := by
  classical
  let D := ∑ x, (d x)^2
  have dd : 0 ≤ D := Finset.sum_nonneg (fun x _ => sq_nonneg _)
  have col (y : α) : ∑ x, e x y = k * d y := by
    calc _ = ∑ x, e y x := Finset.sum_congr rfl (fun x _ => sym _ _)
         _ = _ := row _
  have dx : (∑ x, ∑ _y : α, (d x)^2) = v*D := by
    simp [Finset.sum_const, nsmul_eq_mul, hv, ← Finset.mul_sum, D]
  have dy : (∑ _x : α, ∑ y, (d y)^2) = v*D := by
    simp [Finset.sum_const, nsmul_eq_mul, hv, D]
  have cross : (∑ x, ∑ y, d x * d y) = 0 := by simp_rw [← Finset.mul_sum, d0, mul_zero, Finset.sum_const_zero]
  have c1 : (∑ x, ∑ y, e x y * d x) = k*D := by
    simp_rw [← Finset.sum_mul, row, mul_assoc, ← pow_two, ← Finset.mul_sum]; rfl
  have c2 : (∑ x, ∑ y, e x y * d y) = k*D := by
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, col, mul_assoc, ← pow_two, ← Finset.mul_sum]; rfl
  have id (x y : α) : (v*e x y - k*(d x+d y))^2 =
     v^2*(e x y)^2 - (2*v*k)*(e x y*d x) - (2*v*k)*(e x y*d y) +
     k^2*(d x)^2 + k^2*(d y)^2 + (2*k^2)*(d x*d y) := by ring
  have pos : 0 ≤ ∑ x, ∑ y, (v * e x y - k*(d x+d y))^2 :=
    Finset.sum_nonneg (fun x _ => Finset.sum_nonneg (fun y _ => sq_nonneg _))
  simp_rw [id, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at pos
  rw [ratio, c1, c2, dx, dy, d0] at pos
  simp only [mul_zero, Finset.sum_const_zero] at pos
  change 0 ≤ v^2*(s*D) - _ - _ + _ + _ + _ at pos
  have z : D = 0 := by
    by_contra h
    have h' := mul_neg_of_neg_of_pos neg (lt_of_le_of_ne dd (Ne.symm h))
    nlinarith only [h', pos]
  have hd (x : α) : d x = 0 := by
    have hl := Finset.single_le_sum (f := fun a : α => (d a)^2) (fun y _ => sq_nonneg _) (Finset.mem_univ x)
    change _ ≤ D at hl
    rw [z] at hl; nlinarith [sq_nonneg (d x)]
  refine ⟨hd, ?_⟩
  intro x y
  have u := Finset.single_le_sum (f := fun a : α => (e x a)^2) (fun j _ => sq_nonneg _) (Finset.mem_univ y)
  have t := Finset.single_le_sum (f := fun a : α => ∑ b : α, (e a b)^2)
    (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _)) (Finset.mem_univ x)
  rw [ratio] at t
  change _ ≤ s*D at t
  rw [z, mul_zero] at t; nlinarith [sq_nonneg (e x y)]

/-- Count the intersection polynomial by rows and then by columns; subtract the constant design model. -/
private theorem designParameters {ι α : Type} [Fintype ι] [Fintype α]
    (n : Matrix ι α ℤ) (v m k r l a b : ℤ)
    (hv : (Fintype.card α : ℤ) = v) (hm : (Fintype.card ι : ℤ) = m)
    (h01 : ∀ i x, n i x = 0 ∨ n i x = 1) (hk : ∀ i, ∑ x, n i x = k)
    (hab : ∀ i j, i ≠ j → (∑ x, n i x*n j x) = a ∨ (∑ x, n i x*n j x) = b)
    (hr : m*k = v*r) (hl : v*l + (r-l) = k*r)
    (hc : (a+b)*v*r^2-a*b*m^2+(k-a)*(k-b)*m-2*l*m*k^2+
      v^2*l^2+v*(r^2-l^2)-2*(r-l)*m*k=0)
    (hneg : v*(v*(a+b)-2*k^2)<0) :
    (∀ x, ∑ i, n i x = r) ∧
    (∀ x y, x ≠ y → ∑ i, n i x*n i y = l) := by
  classical
  let ag2 {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℤ) : ℤ := ∑ x, ∑ y, f x y
  have agAdd {α β : Type} [Fintype α] [Fintype β] (f g : α → β → ℤ) :
      ag2 (fun x y => f x y + g x y) = ag2 f + ag2 g := by simp only [ag2, Finset.sum_add_distrib]
  have agSub {α β : Type} [Fintype α] [Fintype β] (f g : α → β → ℤ) :
      ag2 (fun x y => f x y - g x y) = ag2 f - ag2 g := by simp only [ag2, Finset.sum_sub_distrib]
  have agMul {α β : Type} [Fintype α] [Fintype β] (c : ℤ) (f : α → β → ℤ) :
      ag2 (fun x y => c * f x y) = c * ag2 f := by simp only [ag2, Finset.mul_sum]
  have agConst {α β : Type} [Fintype α] [Fintype β] (c : ℤ) :
      ag2 (fun (_:α) (_:β) => c) = (Fintype.card α : ℤ) * Fintype.card β * c := by
    simp [ag2, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  have agDiag {α : Type} [Fintype α] [DecidableEq α] (f : α → ℤ) :
      ag2 (fun x y => if x = y then f x else 0) = ∑ x, f x := by simp [ag2]

  let R (x : α) := ∑ i, n i x
  let G (x y : α) := ∑ i, n i x * n i y
  let S (i j : ι) := ∑ x, n i x * n j x
  let d (x : α) := R x - r
  let e (x y : α) := G x y - l - (if x=y then r-l else 0)
  have gs x y : G x y = G y x := by dsimp [G]; apply Finset.sum_congr rfl; intro i _; exact mul_comm _ _
  have gdiag (x : α) : G x x = R x := by
    apply Finset.sum_congr rfl; intro i _; rcases h01 i x with h|h <;> simp [h]
  have sdiag (i : ι) : S i i = k := by
    rw [← hk i]; apply Finset.sum_congr rfl; intro x _; rcases h01 i x with h|h <;> simp [h]
  have rsum : ∑ x, R x = m*k := by
    change (∑ x, ∑ i, n i x) = _; rw [Finset.sum_comm]; simp [hk, nsmul_eq_mul, hm]
  have dsum : ∑ x, d x = 0 := by
    simp only [d, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, rsum, hv, hr, sub_self]
  have gsum : ag2 G = m*k^2 := by
    have u := gramTotal (fun x i => n i x)
    change ag2 G = ∑ i, (∑ x, n i x)^2 at u
    simpa [hk, nsmul_eq_mul, hm] using u
  have ssum : ag2 S = ∑ x, (R x)^2 := gramTotal n
  have grow (x : α) : ∑ y, G x y = k*R x := by
    change ∑ y, ∑ i, n i x*n i y = _
    rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hk, ← Finset.sum_mul]; exact mul_comm _ _
  have esym (x y : α) : e x y = e y x := by
    dsimp [e]; rw [gs x y]; by_cases h : x=y
    · subst y; rfl
    · simp [h, Ne.symm h]
  have erow (x : α) : ∑ y, e x y = k*d x := by
    simp [e, Finset.sum_sub_distrib, grow, nsmul_eq_mul, hv, d]
    nlinarith only [hl]
  have sumsquares : ag2 (fun x y => (G x y)^2) = ag2 (fun i j => (S i j)^2) := rowgramSq n
  have sp (i j : ι) : (S i j)^2 = (a+b)*S i j - a*b + (if i=j then (k-a)*(k-b) else 0) := by
    by_cases h : i=j
    · subst j; simp [sdiag]; ring
    · simp only [h, if_false, add_zero]
      rcases hab i j h with h' | h' <;> change S i j = _ at h' <;> rw [h'] <;> ring
  have ssq : ag2 (fun i j => (S i j)^2) =
      (a+b)*(∑ x, (R x)^2) - m^2*a*b + m*((k-a)*(k-b)) := by
    simp_rw [sp]; rw [agAdd, agSub, agMul, agConst, agDiag, ssum]
    simp [nsmul_eq_mul, hm]; ring
  have ep (x y : α) : (e x y)^2 =
    (G x y)^2 - (2*l)*G x y + l^2 +
    (if x=y then r^2-l^2-(2*(r-l))*R x else 0) := by
    by_cases h : x=y
    · subst y; simp [e, gdiag]; ring
    · simp [e, h]; ring
  have dp (x : α) : (d x)^2 = (R x)^2 - (2*r)*R x + r^2 := by dsimp [d]; ring
  have rat : ∑ x, ∑ y, (e x y)^2 = (a+b)* ∑ x, (d x)^2 := by
    change ag2 (fun x y => (e x y)^2) = _
    simp_rw [ep, dp]
    rw [agAdd, agAdd, agSub, agMul, agConst, agDiag, sumsquares, ssq, gsum]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum, rsum, hv]
    linear_combination hc + (2*(a+b)*r)*(hr)
  obtain ⟨dz, ez⟩ := varZero d e v k (a+b) hv dsum esym erow rat hneg
  constructor
  · intro x; have h := dz x; dsimp [d] at h; exact sub_eq_zero.mp h
  · intro x y h; have hz := ez x y; simpa [e,h,sub_eq_zero] using hz
private lemma niSize {α : Type} [Fintype α] [DecidableEq α] (B : Finset α) :
    ∑ x : α, (if x ∈ B then (1:ℤ) else 0) = (B.card : ℤ) := by
  classical
  simp [Finset.sum_boole]
private lemma niDot {α : Type} [Fintype α] [DecidableEq α] (B C : Finset α) :
    (∑ x : α, (if x ∈ B then (1:ℤ) else 0) * (if x ∈ C then (1:ℤ) else 0)) = ((B ∩ C).card : ℤ) := by
  rw [← niSize (B∩C)]
  apply Finset.sum_congr rfl; intro x hx
  by_cases hb : x ∈ B <;> by_cases hc : x ∈ C <;> simp [hb, hc]
private lemma niOn {α : Type} [DecidableEq α] (B W : Finset α) :
    (∑ x : W, (if x.val ∈ B then (1:ℤ) else 0)) = ((W ∩ B).card : ℤ) := by
  classical
  rw [Finset.sum_coe_sort W (fun x : α => if x∈B then (1:ℤ) else 0)]
  simp only [Finset.sum_boole]
  congr 1

/-- For an orthogonal subset, every block intersection is even. Its first two moments rule out sizes two and three modulo four. -/
private theorem noOctF (F : Finset (Finset (Fin 21))) (hf : F.card = 105)
    (hs : ∀ B ∈ F, B.card = 8)
    (hi : ∀ B ∈ F, ∀ C ∈ F, B ≠ C → (B∩C).card=2 ∨ (B∩C).card=4) : False := by
  classical
  let n : Matrix F (Fin 21) ℤ := fun i x => (if x ∈ i.val then (1:ℤ) else 0)
  have ho i x : n i x = 0 ∨ n i x = 1 := by dsimp [n]; split_ifs <;> simp
  have hk (i : F) : ∑ x, n i x = 8 := by change ∑ x, (if x ∈ i.val then (1:ℤ) else 0) = _; rw [niSize, hs _ i.property]; norm_num
  have hab (i j : F) (hne : i ≠ j) : (∑ x, n i x*n j x) = 2 ∨ (∑ x, n i x*n j x) = 4 := by
    change (∑ x, (if x ∈ i.val then (1:ℤ) else 0)*(if x ∈ j.val then (1:ℤ) else 0)) = 2 ∨ (∑ x, (if x ∈ i.val then (1:ℤ) else 0)*(if x ∈ j.val then (1:ℤ) else 0)) = 4
    rw [niDot]; obtain h|h := hi _ i.property _ j.property (fun h => hne (Subtype.ext h)) <;> simp [h]
  obtain ⟨repl, pairs⟩ := designParameters n 21 105 8 40 14 2 4 (by simp)
    (by simp [hf]) ho hk hab (by decide) (by decide) (by decide) (by decide)
  apply octads_no F hs
  · intro B hB C hC
    by_cases h : B=C
    · subst C; simp [hs B hB]
    · rcases hi B hB C hC h with h|h <;> simp [h]
  · intro W hW
    let w : ℤ := W.card
    let t (i : F) : ℤ := ∑ x : W, n i x.val
    have ti (i : F) : t i = ((W∩i.val).card : ℤ) := niOn _ _
    have tsum : ∑ i, t i = 40*w := by
      change (∑ i : F, ∑ x : W, n i x.val) = _
      rw [Finset.sum_comm]; simp_rw [repl]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_coe, w]; ring
    have gi (x y : W) : ∑ i : F, n i x.val * n i y.val = 14 + (if x=y then 26 else 0) := by
      by_cases h : x=y
      · subst y; trans ∑ i : F, n i x.val
        · apply Finset.sum_congr rfl; intro i _; rcases ho i x.val with h|h <;> simp [h]
        · rw [repl]; norm_num
      · rw [pairs _ _ (fun hh => h (Subtype.ext hh))]; simp [h]
    have tsq : ∑ i, (t i)^2 = 14*w^2+26*w := by
      have g := gramTotal (fun x : W => fun i : F => n i x.val)
      change (∑ x : W, ∑ y : W, ∑ i : F, n i x.val*n i y.val) = ∑ i : F, (t i)^2 at g
      rw [← g]; simp_rw [gi, Finset.sum_add_distrib]
      have dg : (∑ x : W, ∑ y : W, if x=y then (26:ℤ) else 0) = (W.card:ℤ)*26 := by
        simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, Fintype.card_coe]
      rw [dg]; simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_coe, w]; ring
    have mod8 (i : F) : 8 ∣ (t i)^2-2*t i := by
      have z := hW i.val i.property
      have ti0 := ti i
      have he : 2 ∣ t i := by rw [ti0]; exact_mod_cast Nat.dvd_of_mod_eq_zero z
      obtain ⟨a, ha⟩ := he
      have hh : 2 ∣ a*(a-1) := by
        rcases Int.even_or_odd a with ⟨j,hj⟩|⟨j,hj⟩
        · use j*(a-1); linear_combination (a-1)*hj
        · use a*j; linear_combination a*hj
      obtain ⟨z,hz⟩ := hh
      use z
      rw [ha]; linear_combination 4*hz
    have eight : 8 ∣ ∑ i : F, ((t i)^2-2*t i) := Finset.dvd_sum (fun i _ => mod8 i)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, tsq, tsum] at eight
    have hres : w%4=0 ∨ w%4=1 := by
      obtain ⟨z,hz⟩ := eight
      have alt : w%4=0 ∨ w%4=1 ∨ w%4=2 ∨ w%4=3 := by omega
      rcases alt with h|h|h|h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; have hw : w=4*(w/4)+2 := by omega
        rw [hw] at hz
        have : 8*(28*(w/4)^2+1*(w/4)-7-z)=-4 := by nlinarith only [hz]
        omega
      · exfalso; have hw : w=4*(w/4)+3 := by omega
        rw [hw] at hz
        have : 8*(28*(w/4)^2+15*(w/4)-5-z)= -4 := by nlinarith only [hz]
        omega
    dsimp [w] at hres
    omega

/-- Complement 105 hypothetical thirteen-sets to octads, preserving the prescribed pair intersections. -/
private theorem twentyOneStrict (F : Finset (Finset (Fin 21)))
    (hs : ∀ B ∈ F, B.card = 13)
    (hi : ∀ B ∈ F, ∀ C ∈ F, B ≠ C → (B∩C).card=7 ∨ (B∩C).card=9) : F.card < 105 := by
  classical
  by_contra! h
  obtain ⟨G, hg, hc⟩ := Finset.exists_subset_card_eq h
  let E := G.image (fun B : Finset (Fin 21) => Bᶜ)
  have hE : E.card = 105 := by
    change (G.image _).card = _
    rw [Finset.card_image_of_injective _ compl_injective, hc]
  apply noOctF E hE
  · intro X hX
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hX
    rw [Finset.card_compl, hs _ (hg hB)]; decide
  · intro X hX Y hY hne
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hX
    obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hY
    rw [← Finset.compl_union, Finset.card_compl]
    have hcard := Finset.card_union_add_card_inter B C
    have h1 := hs _ (hg hB)
    have h2 := hs _ (hg hC)
    have hbc : B ≠ C := fun h => hne (congrArg (fun s : Finset (Fin 21) => sᶜ) h)
    have hh := hi _ (hg hB) _ (hg hC) hbc
    simp only [Fintype.card_fin]; omega
/-- Equality on 49 points forces a 2-(49,13,13) design with replication 52. -/
private theorem fortyNineEquality (F : Finset (Finset (Fin 49))) (hf : F.card = 196)
    (hs : ∀ B ∈ F, B.card = 13)
    (hi : ∀ B ∈ F, ∀ C ∈ F, B ≠ C → (B∩C).card=1 ∨ (B∩C).card=4) :
    (∀ x : Fin 49, (F.filter (fun B => x ∈ B)).card = 52) ∧
    (∀ x y : Fin 49, x ≠ y → (F.filter (fun B => x ∈ B ∧ y ∈ B)).card = 13) := by
  classical
  let n : Matrix F (Fin 49) ℤ := fun i x => (if x ∈ i.val then (1:ℤ) else 0)
  have ho i x : n i x = 0 ∨ n i x = 1 := by dsimp [n]; split_ifs <;> simp
  have hk (i : F) : ∑ x, n i x = 13 := by change ∑ x, (if x ∈ i.val then (1:ℤ) else 0) = _; rw [niSize, hs _ i.property]; norm_num
  have hab (i j : F) (hne : i ≠ j) : (∑ x, n i x*n j x) = 1 ∨ (∑ x, n i x*n j x) = 4 := by
    change (∑ x, (if x ∈ i.val then (1:ℤ) else 0)*(if x ∈ j.val then (1:ℤ) else 0)) = 1 ∨ (∑ x, (if x ∈ i.val then (1:ℤ) else 0)*(if x ∈ j.val then (1:ℤ) else 0)) = 4
    rw [niDot]; obtain h|h := hi _ i.property _ j.property (fun h => hne (Subtype.ext h)) <;> simp [h]
  obtain ⟨repl, pairs⟩ := designParameters n 49 196 13 52 13 1 4 (by simp)
    (by simp [hf]) ho hk hab (by decide) (by decide) (by decide) (by decide)
  constructor
  · intro x
    have h := repl x
    change (∑ i : F, (if x ∈ i.val then (1:ℤ) else 0)) = 52 at h
    rw [Finset.sum_coe_sort F (fun B : Finset (Fin 49) => (if x ∈ B then (1:ℤ) else 0))] at h
    simp only [Finset.sum_boole] at h
    exact_mod_cast h
  · intro x y hne
    have h := pairs x y hne
    change (∑ i : F, (if x ∈ i.val then (1:ℤ) else 0) * (if y ∈ i.val then (1:ℤ) else 0)) = 13 at h
    rw [Finset.sum_coe_sort F (fun B : Finset (Fin 49) => (if x ∈ B then (1:ℤ) else 0) * (if y ∈ B then (1:ℤ) else 0))] at h
    have cp (B : Finset (Fin 49)) : (if x ∈ B then (1:ℤ) else 0) * (if y ∈ B then (1:ℤ) else 0) = if x∈B ∧ y∈B then 1 else 0 := by
      by_cases xx : x∈B <;> by_cases yy : y∈B <;> simp [xx,yy]
    simp_rw [cp] at h
    simp only [Finset.sum_boole] at h
    exact_mod_cast h
/-- The graph obstruction. The last condition is the specified independent set
of size 49; the matrix-product identity enforces degree 52 and common-neighbor
counts three and thirteen. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = 196 →
    ¬ ∃ A : Matrix (Fin 49 ⊕ V) (Fin 49 ⊕ V) ℤ,
      (∀ i j, A i j = A j i) ∧ (∀ i, A i i = 0) ∧
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧
      (∀ i j, (A * A) i j = (if i = j then 39 else 0) + 13 - 10 * A i j) ∧
      (∀ x y : Fin 49, A (.inl x) (.inl y) = 0)

/-- The incidence construction. From a quasi-symmetric 2-design with these
parameters, construct the extended graph on its 49 points and 196 blocks.
No graph nonexistence hypothesis enters this direction. -/
def H2 : Prop :=
  ∀ F : Finset (Finset (Fin 49)), F.card = 196 →
    (∀ B ∈ F, B.card = 13) →
    (∀ B ∈ F, ∀ C ∈ F, B ≠ C → (B ∩ C).card = 1 ∨ (B ∩ C).card = 4) →
    (∀ x : Fin 49, (F.filter (fun B => x ∈ B)).card = 52) →
    (∀ x y : Fin 49, x ≠ y → (F.filter (fun B => x ∈ B ∧ y ∈ B)).card = 13) →
    ∃ A : Matrix (Fin 49 ⊕ ↥F) (Fin 49 ⊕ ↥F) ℤ,
      (∀ i j, A i j = A j i) ∧ (∀ i, A i i = 0) ∧
      (∀ i j, A i j = 0 ∨ A i j = 1) ∧
      (∀ i j, (A * A) i j = (if i = j then 39 else 0) + 13 - 10 * A i j) ∧
      (∀ x y : Fin 49, A (.inl x) (.inl y) = 0)

theorem main : H1 → H2 → type_of% @OMA.S_mo_191526.main := by
  classical
  intro h1 h2
  constructor
  · intro F hf
    by_contra! h
    obtain ⟨E, hE, hcard⟩ := Finset.exists_subset_card_eq h
    have hs : ∀ B ∈ E, B.card = 13 := fun B b => hf.1 B (hE b)
    have hi : ∀ B ∈ E, ∀ C ∈ E, B ≠ C → (B ∩ C).card = 1 ∨ (B ∩ C).card = 4 :=
      fun B b C c hne => hf.2 B (hE b) C (hE c) hne
    obtain ⟨hr, hp⟩ := fortyNineEquality E hcard hs hi
    exact h1 E (by simpa using hcard) (h2 E hcard hs hi hr hp)
  · intro F hf
    exact twentyOneStrict F hf.1 hf.2

end OMA.R_mo_191526_R1
