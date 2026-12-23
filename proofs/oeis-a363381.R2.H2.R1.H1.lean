import OMAReductions.R_oeis_a363381_R2_H2_R1

/-!
# No-swapping tilings of an odd-prime square
Target: `oeis-a363381.R2.H2.R1.H1`.

The cyclotomic projection and determinant argument is reused from
`reductions/oeis-a363381.R2.lean` (the theorem-local `official_counts`
and its prerequisites). The Klein four determinant calculation and the
identity-present contradiction are reused from
`reductions/oeis-a363381.R2.H2.R1.lean`. Both are attributed to their
authors in the upstream reduction files and history.
The additional step is an affine reflection of the entire board, making
one tile's orientation the identity without introducing coordinate swaps.
-/

namespace A363381NoSwap

open OMA.S_oeis_a363381 Finset Polynomial Matrix

private lemma det_V4 (a b c d : ℤ) :
    Matrix.det !![a, b, c, d; b, a, d, c; c, d, a, b; d, c, b, a] =
      (a + b + c + d) * (a - b + c - d) * (a + b - c - d) * (a - b - c + d) := by
  let M : Matrix (Fin 4) (Fin 4) ℤ := !![a, b, c, d; b, a, d, c; c, d, a, b; d, c, b, a]
  let H : Matrix (Fin 4) (Fin 4) ℤ := !![1, 1, 1, 1; 1, -1, 1, -1; 1, 1, -1, -1; 1, -1, -1, 1]
  let D : Matrix (Fin 4) (Fin 4) ℤ :=
    Matrix.diagonal ![a + b + c + d, a - b + c - d, a + b - c - d, a - b - c + d]
  have hHM : H * M = D * H := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, M, D, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal] <;> ring
  have hHH : H * H = Matrix.diagonal ![4, 4, 4, 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal]
  have hsq : H.det * H.det = 256 := by
    have h1 := congrArg Matrix.det hHH
    rw [Matrix.det_mul, Matrix.det_diagonal] at h1
    simpa [Fin.prod_univ_four] using h1
  have hne : H.det ≠ 0 := by intro h0; rw [h0] at hsq; norm_num at hsq
  have hmul := congrArg Matrix.det hHM
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hmul
  have hprod : (∏ i : Fin 4, (![a + b + c + d, a - b + c - d, a + b - c - d, a - b - c + d] : Fin 4 → ℤ) i) =
      (a + b + c + d) * (a - b + c - d) * (a + b - c - d) * (a - b - c + d) := by
    simp [Fin.prod_univ_four, mul_assoc]
  rw [hprod, mul_comm H.det M.det] at hmul
  exact mul_right_cancel₀ hne hmul

private lemma s4_hom :
    let s4 : Multiplicative (ZMod 2 × ZMod 2) → Motion := fun g =>
      ⟨false, decide (g.toAdd.1 = 1), decide (g.toAdd.2 = 1)⟩
    s4 1 = ⟨false, false, false⟩ ∧
    (∀ h g : Multiplicative (ZMod 2 × ZMod 2), s4 (h * g) =
      ⟨(s4 h).swap.xor (s4 g).swap,
       (s4 h).negx.xor (if (s4 h).swap then (s4 g).negy else (s4 g).negx),
       (s4 h).negy.xor (if (s4 h).swap then (s4 g).negx else (s4 g).negy)⟩) := by
  refine ⟨rfl, fun h g => ?_⟩
  rcases h with ⟨h1, h2⟩
  rcases g with ⟨g1, g2⟩
  fin_cases h1 <;> fin_cases h2 <;> fin_cases g1 <;> fin_cases g2 <;> rfl

private lemma v4_inv_mul (x y : ZMod 2 × ZMod 2) :
    (Multiplicative.ofAdd x)⁻¹ * Multiplicative.ofAdd y = Multiplicative.ofAdd (y - x) := by
  change Multiplicative.ofAdd (-x + y) = Multiplicative.ofAdd (y - x)
  rw [sub_eq_neg_add]
set_option maxHeartbeats 8000000 in
theorem solution_impl : OMA.R_oeis_a363381_R2_H2_R1.H1 := by
  classical
  let folded {α : Type} (p : ℕ) (hp : 0<p) (S : Finset α) (f : α→ℕ) (i : Fin p) : ℕ :=
    (S.filter (fun a => (⟨f a%p,Nat.mod_lt _ hp⟩ : Fin p)=i)).card
  have histogram_one {α : Type} {p : ℕ} (hp : p.Prime) (S : Finset α) (f : α→ℕ)
      (mass : S.card=p) (div : cyclotomic p ℤ ∣ ∑ a∈S,(X : ℤ[X])^(f a)) (i : Fin p) :
      folded p hp.pos S f i=1 := by
    classical
    let ζ : ℂ := Complex.exp (2*Real.pi*Complex.I/p)
    have primitive : IsPrimitiveRoot ζ p := Complex.isPrimitiveRoot_exp p hp.ne_zero
    obtain ⟨w,hw⟩ := (primitive.minpoly_dvd_cyclotomic hp.pos).trans div
    have vanish : aeval ζ (∑ a∈S,(X : ℤ[X])^(f a))=0 := by
      rw [hw,map_mul,minpoly.aeval,zero_mul]
    let g (a : α) : Fin p := ⟨f a%p,Nat.mod_lt _ hp.pos⟩
    let h (j : Fin p) := folded p hp.pos S f j
    have fourier : ∑ j : Fin p, ((h j : ℤ):ℂ)*ζ^j.val = 0 := by
      calc
        _ = ∑ j : Fin p, ∑ _a ∈ S.filter (fun a => g a=j), ζ^j.val := by
          simp [h,folded,g,nsmul_eq_mul]
        _ = ∑ a ∈ S, ζ^(g a).val := Finset.sum_fiberwise' S g (fun j => ζ^j.val)
        _ = ∑ a ∈ S, ζ^(f a) := by
          apply sum_congr rfl
          intro a _
          change ζ^(f a%p)=_
          rw [primitive.eq_orderOf,pow_mod_orderOf]
        _ = 0 := by simpa using vanish
    have flat := (IsPrimitiveRoot.sum_eq_zero_iff_forall_eq_int hp primitive (fun j => (h j : ℤ))).mp fourier
    have same (j : Fin p) : h j=h i := by exact_mod_cast flat j i
    have total : ∑ j : Fin p, h j = p := by
      simpa [h,folded,g,mass] using Finset.sum_card_fiberwise_eq_card_filter S univ g
    calc
      folded p hp.pos S f i = h i := rfl
      _ = 1 := by
        have eq : p * h i=p*1 := by simpa [same,mass] using total
        exact Nat.eq_of_mul_eq_mul_left hp.pos eq
  have colliding_projection {α : Type} {p : ℕ} (hp : p.Prime) (S : Finset α)
      (f : α→ℕ) (mass : S.card=p) {a b : α} (ha : a∈S) (hb : b∈S)
      (ne : a≠b) (collide : f a%p=f b%p) :
      ¬cyclotomic p ℤ ∣ ∑ z∈S,(X : ℤ[X])^(f z) := by
    classical
    intro dv
    let g (z : α) : Fin p := ⟨f z%p,Nat.mod_lt _ hp.pos⟩
    have eq : g b=g a := Fin.ext collide.symm
    have sub : ({a,b}:Finset α) ⊆ S.filter (fun z => g z=g a) := by
      intro z hz
      simp only [mem_insert,mem_singleton] at hz
      rcases hz with rfl|rfl
      · exact mem_filter.mpr ⟨ha,rfl⟩
      · exact mem_filter.mpr ⟨hb,eq⟩
    have wide := card_le_card sub
    have one := histogram_one hp S f mass dv (g a)
    change (S.filter (fun z => g z=g a)).card=1 at one
    simp [ne,one] at wide
  let rowBar (p : ℕ) (y : ℤ) : Finset Cell := (range p).image (fun x : ℕ => ((x : ℤ),y))
  let columnBar (p : ℕ) (x : ℤ) : Finset Cell := (range p).image (fun y : ℕ => (x,(y : ℤ)))
  let boardBounds (p : ℕ) (S : Finset Cell) : Prop :=
    ∀ a∈S, 0≤a.1 ∧ a.1<(p:ℤ) ∧ 0≤a.2 ∧ a.2<(p:ℤ)
  have bounds_of_board {p : ℕ} {S : Finset Cell}
      (inside : S ⊆ ((range p).product (range p)).image
        (fun a : ℕ×ℕ => ((a.1:ℤ),(a.2:ℤ)))) : boardBounds p S := by
    intro a ha
    obtain ⟨⟨u,v⟩,uv,rfl⟩ := mem_image.mp (inside ha)
    obtain ⟨hu,hv⟩ := mem_product.mp uv
    simp only [mem_range] at hu hv
    dsimp
    omega
  have skew_cells {p : ℕ} {S : Finset Cell} (mass : S.card=p)
      (bounds : boardBounds p S) (noRow : ∀ y,S≠rowBar p y) (noColumn : ∀ x,S≠columnBar p x)
      (pos : 0<p) : ∃ a∈S, ∃ b∈S, a.1≠b.1 ∧ a.2≠b.2 := by
    have nonempty : S.Nonempty := card_pos.mp (mass ▸ pos)
    obtain ⟨a,ha⟩ := nonempty
    have varyX : ∃ b∈S, b.1≠a.1 := by
      by_contra! same
      apply noColumn a.1
      apply eq_of_subset_of_card_le
      · intro x hx
        have bx := bounds x hx
        exact mem_image.mpr ⟨x.2.toNat,mem_range.mpr (by omega),Prod.ext (same x hx).symm (by omega)⟩
      · exact (card_image_le.trans (by simp [mass]))
    obtain ⟨b,hb,bx⟩ := varyX
    by_contra! apart
    have byeq := apart b hb a ha bx
    apply noRow a.2
    apply eq_of_subset_of_card_le
    · intro x hx
      have row : x.2=a.2 := by
        by_cases xx : x.1=a.1
        · exact (apart x hx b hb (by simpa [xx] using bx.symm)).trans byeq
        · exact apart x hx a ha xx
      have bp := bounds x hx
      exact mem_image.mpr ⟨x.1.toNat,mem_range.mpr (by omega),Prod.ext (by omega) row.symm⟩
    · exact (card_image_le.trans (by simp [mass]))
  let projectedExponent (c : ℕ) (a : Cell) : ℕ := a.1.toNat+c*a.2.toNat
  have bad_slope {p : ℕ} (hp : p.Prime) {S : Finset Cell} (bounds : boardBounds p S)
      {a b : Cell} (ha : a∈S) (hb : b∈S) (dx : a.1≠b.1) (dy : a.2≠b.2) :
      ∃ c : ℕ, 0<c ∧ c<p ∧ projectedExponent c a%p=projectedExponent c b%p := by
    let _ : Fact p.Prime := ⟨hp⟩
    have aa := bounds a ha
    have bb := bounds b hb
    have inj' (x y : ℤ) (hx : 0≤x) (hy : 0≤y) (xp : x<(p:ℤ)) (yp : y<(p:ℤ))
        (eq : (x.toNat : ZMod p)=y.toNat) : x=y := by
      have he := (ZMod.natCast_eq_natCast_iff' _ _ _).mp eq
      rw [Nat.mod_eq_of_lt (by omega : x.toNat<p),Nat.mod_eq_of_lt (by omega : y.toNat<p)] at he
      omega
    have xne : (b.1.toNat : ZMod p)-a.1.toNat≠0 := sub_ne_zero.mpr
      (fun eq => dx (inj' _ _ bb.1 aa.1 bb.2.1 aa.2.1 eq).symm)
    have yne : (a.2.toNat : ZMod p)-b.2.toNat≠0 := sub_ne_zero.mpr
      (fun eq => dy (inj' _ _ aa.2.2.1 bb.2.2.1 aa.2.2.2 bb.2.2.2 eq))
    let C : ZMod p := ((b.1.toNat : ZMod p)-a.1.toNat)/(a.2.toNat-b.2.toNat)
    have cn : C≠0 := div_ne_zero xne yne
    refine ⟨C.val,Nat.pos_of_ne_zero (fun zero => cn (by simpa using congrArg (fun n : ℕ => (n:ZMod p)) zero)),
      ZMod.val_lt C,?_⟩
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    simp only [projectedExponent,Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val]
    have relation : C*((a.2.toNat:ZMod p)-b.2.toNat)=(b.1.toNat:ZMod p)-a.1.toNat :=
      div_mul_cancel₀ _ yne
    linear_combination relation
  have nonbar_projection {p : ℕ} (hp : p.Prime) (S : Finset Cell) (mass : S.card=p)
      (bounds : boardBounds p S) (noRow : ∀ y,S≠rowBar p y) (noColumn : ∀ x,S≠columnBar p x) :
      ∃ c : ℕ, 0<c ∧ c<p ∧ ¬cyclotomic p ℤ ∣ ∑ a∈S,(X : ℤ[X])^(projectedExponent c a) := by
    obtain ⟨a,ha,b,hb,dx,dy⟩ := skew_cells mass bounds noRow noColumn hp.pos
    obtain ⟨c,pos,lt,collide⟩ := bad_slope hp bounds ha hb dx dy
    exact ⟨c,pos,lt,colliding_projection hp S _ mass ha hb (fun e => dx (congrArg Prod.fst e)) collide⟩
  let mask (c : ℕ) (P : Finset (ℕ × ℕ)) : ℤ[X] :=
    ∑ z ∈ P, X^(z.1+c*z.2)
  have square_mask (p c : ℕ) [Fact p.Prime] :
      mask c (range p ×ˢ range p) =
        cyclotomic p ℤ * expand ℤ c (cyclotomic p ℤ) := by
    rw [cyclotomic_prime]
    simp only [mask, Finset.sum_product, pow_add, map_sum, map_pow, expand_X, ← pow_mul]
    simp only [sum_mul, mul_sum]
    exact Finset.sum_comm
  have cyclotomic_dvd_expand {p c : ℕ} [Fact p.Prime] (cop : c.Coprime p) :
      cyclotomic p ℤ ∣ expand ℤ c (cyclotomic p ℤ) := by
    have hp := (Fact.out : Nat.Prime p).pos
    have prim := Complex.isPrimitiveRoot_exp _ hp.ne'
    rw [cyclotomic_eq_minpoly prim hp]
    apply minpoly.isIntegrallyClosed_dvd (prim.isIntegral hp)
    rw [← eval_map_algebraMap, map_expand, expand_eval, ← IsRoot.def,
        ← cyclotomic_eq_minpoly prim hp, map_cyclotomic, @isRoot_cyclotomic_iff]
    exact prim.pow_of_coprime c cop
  have square_factor {p c : ℕ} [Fact p.Prime] (cop : c.Coprime p) :
      cyclotomic p ℤ ^ 2 ∣ mask c (range p ×ˢ range p) := by
    rw [square_mask,pow_two]
    exact mul_dvd_mul_left _ (cyclotomic_dvd_expand cop)
  have projected_count {ι : Type} [Fintype ι] [DecidableEq ι]
      {p c : ℕ} [Fact p.Prime] (cop : c.Coprime p)
      (M : Matrix ι ι ℤ[X]) (tiles units : ι → ℤ[X]) (i : ι)
      (nonvanishing : ¬cyclotomic p ℤ ∣ tiles i)
      (part : M *ᵥ tiles = mask c (range p ×ˢ range p) • units) :
      (p:ℤ)^2 ∣ (M.map (eval 1)).det := by
    obtain ⟨w,hw⟩ := square_factor cop
    have at_i := congrFun (congrArg (fun v => M.adjugate *ᵥ v) part) i
    rw [mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec,mulVec_smul] at at_i
    change M.det * tiles i = mask c (range p ×ˢ range p) * _ at at_i
    have rel : IsRelPrime (cyclotomic p ℤ) (tiles i) :=
      (cyclotomic.irreducible (Fact.out : Nat.Prime p).pos).isRelPrime_iff_not_dvd.mpr nonvanishing
    have prod : (cyclotomic p ℤ)^2 ∣ M.det * tiles i := by
      rw [at_i,hw]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
    have powrel : IsRelPrime (cyclotomic p ℤ ^ 2) (tiles i) := rel.pow_left
    have dv := powrel.dvd_of_dvd_mul_right prod
    obtain ⟨q,hq⟩ := dv
    refine ⟨q.eval 1,?_⟩
    change ((evalRingHom (1:ℤ)).mapMatrix M).det = _
    rw [← RingHom.map_det]
    simpa [eval_one_cyclotomic_prime] using congrArg (evalRingHom (1:ℤ)) hq
  let shifts {G I : Type} [Group G] [DecidableEq G] [Fintype I]
      (orient : I → G) (offset : G → I → ℕ) (h j : G) : ℤ[X] :=
    ∑ i, if h*orient i=j then X^(offset h i) else 0
  have shift_count {G I : Type} [Group G] [DecidableEq G] [Fintype I]
      (orient : I → G) (offset : G → I → ℕ) (h j : G) :
      (shifts orient offset h j).eval 1 =
        ((univ.filter (fun i => h*orient i=j)).card:ℤ) := by
    classical
    simp [shifts,Finset.sum_ite,Polynomial.eval_finsetSum]
  have rows_of_tiling {G I T B : Type} [Group G] [DecidableEq G] [Fintype G]
      [Fintype I] [Fintype T] [Fintype B]
      (orient : I → G) (offset : G → I → ℕ) (common : ℕ)
      (tileWeight : G → T → ℕ) (boardWeight : B → ℕ)
      (cover : G → I × T ≃ B)
      (move : ∀ h i z, common + boardWeight (cover h (i,z)) =
        offset h i + tileWeight (h*orient i) z) :
      (shifts orient offset) *ᵥ (fun j => ∑ z, (X:ℤ[X])^(tileWeight j z)) =
        (∑ b, (X:ℤ[X])^(boardWeight b)) • (fun _ => X^common) := by
    classical
    funext h
    change (∑ j, shifts orient offset h j * ∑ z, (X:ℤ[X])^(tileWeight j z)) =
      (∑ b, (X:ℤ[X])^(boardWeight b)) * X^common
    calc
      _ = ∑ i, ∑ z, (X:ℤ[X])^(offset h i + tileWeight (h*orient i) z) := by
        simp only [shifts,sum_mul]
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        simp [ite_mul,Finset.mul_sum,pow_add]
      _ = ∑ w : I × T, (X:ℤ[X])^(common+boardWeight (cover h w)) := by
        rw [Fintype.sum_prod_type]
        apply sum_congr rfl
        intro i _
        apply sum_congr rfl
        intro z _
        rw [move]
      _ = ∑ b, (X:ℤ[X])^(common + boardWeight b) :=
        (cover h).sum_comp (fun b => (X:ℤ[X])^(common + boardWeight b))
      _ = _ := by simp [pow_add,Finset.mul_sum,mul_comm]
  let coord {p : ℕ} (b : (Fin p × Fin p)) : ℤ × ℤ := (b.1.val,b.2.val)
  let weight {p : ℕ} (c : ℕ) (b : (Fin p × Fin p)) : ℕ := b.1.val+c*b.2.val
  let linWeight (c : ℕ) (z : ℤ × ℤ) : ℤ := z.1+c*z.2
  have cast_weight {p : ℕ} (c : ℕ) (b : (Fin p × Fin p)) :
      (weight c b : ℤ)=linWeight c (coord b) := by simp [weight,linWeight,coord]
  have board_sum (p c : ℕ) :
      (∑ b : (Fin p × Fin p), (X:ℤ[X])^(weight c b)) = mask c (range p ×ˢ range p) := by
    rw [Fintype.sum_prod_type]
    simp only [mask,sum_product,weight]
    simp_rw [← Fin.sum_univ_eq_sum_range]
  have tiling_determinant {G : Type} [Group G] [Fintype G] [DecidableEq G]
      {p : ℕ} (hp : p.Prime) (P : Finset Cell) (mass : P.card=p)
      (bounds : boardBounds p P) (noRow : ∀ y, P≠rowBar p y)
      (noCol : ∀ x, P≠columnBar p x)
      (place : P → (Fin p × Fin p)) (coordinates : ∀ z,coord (place z)=z.val)
      (act : G → Equiv.Perm ((Fin p × Fin p))) (identity : ∀ z,act 1 z=z)
      (compose : ∀ h g z, act h (act g z)=act (h*g) z)
      (linear : G → Cell → Cell)
      (affine : ∀ h u v, coord (act h u)-coord (act h v)=linear h (coord u-coord v))
      (orient : Fin p → G) (shift : Fin p → Cell)
      (cover : Fin p × P ≃ (Fin p × Fin p))
      (copies : ∀ i z, coord (cover (i,z))-coord (act (orient i) (place z))=shift i) :
      (p:ℤ)^2 ∣ Matrix.det (fun h j : G =>
        ((univ.filter (fun i : Fin p => h*orient i=j)).card:ℤ)) := by
    classical
    let _ : Fact p.Prime := ⟨hp⟩
    obtain ⟨c,cp,small,miss⟩ := nonbar_projection hp P mass bounds noRow noCol
    have cop : c.Coprime p := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt cp small)).symm
    let delta (h : G) (i : Fin p) := linWeight c (linear h (shift i))
    let K := ∑ v : G × Fin p, (delta v.1 v.2).natAbs
    let off (h : G) (i : Fin p) := ((K:ℤ)+delta h i).toNat
    have offset_eq (h : G) (i : Fin p) : (off h i:ℤ) = (K:ℤ)+delta h i := by
      have lim : (delta h i).natAbs ≤ K := Finset.single_le_sum (f := fun v : G × Fin p =>
        (delta v.1 v.2).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ (h,i))
      dsimp [off]
      omega
    let w (j : G) (z : P) := weight c (act j (place z))
    have mv (h : G) (i : Fin p) (z : P) :
        K+weight c ((cover.trans (act h)) (i,z))=off h i+w (h*orient i) z := by
      have geom := affine h (cover (i,z)) (act (orient i) (place z))
      rw [compose,copies] at geom
      have dx := congrArg Prod.fst geom
      have dy := congrArg Prod.snd geom
      change (coord _).1 - (coord _).1 = (linear h (shift i)).1 at dx
      change (coord _).2 - (coord _).2 = (linear h (shift i)).2 at dy
      apply Nat.cast_injective (R:=ℤ)
      simp only [Nat.cast_add,offset_eq,w,cast_weight,Equiv.trans_apply,delta,linWeight]
      linear_combination dx+(c:ℤ)*dy
    have part := rows_of_tiling orient off K w (weight c) (fun h => cover.trans (act h)) mv
    rw [board_sum] at part
    have tile_miss : ¬ cyclotomic p ℤ ∣ ∑ z : P, (X:ℤ[X])^(w 1 z) := by
      have ident (z : P) : w 1 z = projectedExponent c z.val := by
        dsimp [w]
        rw [identity]
        have v := coordinates z
        have dx := congrArg Prod.fst v
        have dy := congrArg Prod.snd v
        simp only [coord] at dx dy
        simp [weight,projectedExponent,←dx,←dy]
      rw [← Finset.sum_attach P (fun a => (X:ℤ[X])^(projectedExponent c a))] at miss
      simpa only [ident,Finset.univ_eq_attach] using miss
    have dv := projected_count cop (shifts orient off) _ _ (1:G) tile_miss part
    convert dv using 2
    apply congrArg Matrix.det
    apply Matrix.ext
    intro h j
    exact (shift_count orient off h j).symm
  let composeMotion (a b : Motion) : Motion :=
    ⟨a.swap.xor b.swap, a.negx.xor (if a.swap then b.negy else b.negx),
      a.negy.xor (if a.swap then b.negx else b.negy)⟩
  let boardMove {p : ℕ} (m : Motion) : Equiv.Perm ((Fin p × Fin p)) :=
    let swap := if m.swap then Equiv.prodComm (Fin p) (Fin p) else Equiv.refl _
    let x := if m.negx then Fin.revPerm else Equiv.refl (Fin p)
    let y := if m.negy then Fin.revPerm else Equiv.refl (Fin p)
    swap.trans (Equiv.prodCongr x y)
  have board_comp {p : ℕ} (a b : Motion) (z : (Fin p × Fin p)) :
      boardMove a (boardMove b z)=boardMove (composeMotion a b) z := by
    rcases a with ⟨sa,xa,ya⟩
    rcases b with ⟨sb,xb,yb⟩
    cases sa <;> cases xa <;> cases ya <;> cases sb <;> cases xb <;> cases yb <;>
      ext <;> simp [boardMove,composeMotion]
  let origin (p : ℕ) (m : Motion) : Cell :=
    (if m.negx then (p:ℤ)-1 else 0, if m.negy then (p:ℤ)-1 else 0)
  have board_formula {p : ℕ} (m : Motion) (z : (Fin p × Fin p)) :
      coord (boardMove m z)=m.move (coord z)+origin p m := by
    obtain ⟨x,y⟩ := z
    have hx := x.isLt
    have hy := y.isLt
    rcases m with ⟨s,a,b⟩
    cases s <;> cases a <;> cases b <;> apply Prod.ext <;>
      simp [boardMove,coord,origin,Motion.move,Fin.val_rev] <;> omega
  have linear_sub (m : Motion) (u v : Cell) :
      m.move u-m.move v=m.move (u-v) := by
    rcases m with ⟨s,a,b⟩
    cases s <;> cases a <;> cases b <;> ext <;> simp [Motion.move] <;> abel
  have move_inj (m : Motion) : Function.Injective m.move := by
    rcases m with ⟨s,a,b⟩
    cases s <;> cases a <;> cases b <;> rintro ⟨x,y⟩ ⟨z,w⟩ eq <;>
      simpa [Motion.move,Prod.ext_iff,and_comm] using eq
  have point_bounds {p : ℕ} {a : Cell} (mem : a∈board p) :
      0 ≤ a.1 ∧ a.1 < (p:ℤ) ∧ 0 ≤ a.2 ∧ a.2 < (p:ℤ) := by
    exact bounds_of_board (S:=board p) (fun _ h=>h) a mem
  let locate {p : ℕ} (a : Cell) (mem : a∈board p) : (Fin p × Fin p) :=
    have h := point_bounds mem
    (⟨a.1.toNat,by omega⟩,⟨a.2.toNat,by omega⟩)
  have located {p : ℕ} (a : Cell) (mem : a∈board p) :
      coord (locate a mem)=a := by
    have h := point_bounds mem
    ext <;> simp [coord,locate] <;> omega
  have coord_mem {p : ℕ} (z : (Fin p × Fin p)) : coord z ∈ board p :=
    Finset.mem_image.mpr ⟨(z.1.val,z.2.val),by simp,rfl⟩
  have coord_inj (p : ℕ) : Function.Injective (@coord p) := by
    rintro ⟨a,b⟩ ⟨c,d⟩ eq
    have dx := congrArg Prod.fst eq
    have dy := congrArg Prod.snd eq
    change (a.val:ℤ)=(c.val:ℤ) at dx
    change (b.val:ℤ)=(d.val:ℤ) at dy
    exact Prod.ext (Fin.ext (by exact_mod_cast dx)) (Fin.ext (by exact_mod_cast dy))
  have official_counts {G : Type} [Group G] [Fintype G] [DecidableEq G]
      {p : ℕ} (hp : p.Prime) (P : Finset Cell) (mass : P.card=p) (inside : P⊆board p)
      (noRow : ∀ y,P≠rowBar p y) (noCol : ∀ x,P≠columnBar p x)
      (sym : G → Motion) (identity : sym 1=⟨false,false,false⟩)
      (comp : ∀ h g,sym (h*g)=composeMotion (sym h) (sym g))
      (orient : Fin p → G) (v : Fin p → Cell)
      (fits : ∀ i,copy P (sym (orient i)) (v i) ⊆ board p)
      (apart : ∀ i j,i≠j → copy P (sym (orient i)) (v i) ∩ copy P (sym (orient j)) (v j)=∅)
      (fills : ∀ z,z∈board p → ∃ i,z∈copy P (sym (orient i)) (v i)) :
      (p:ℤ)^2 ∣ Matrix.det (fun h j : G =>
        ((univ.filter (fun i : Fin p => h*orient i=j)).card:ℤ)) := by
    classical
    let place (z : P) := locate z.val (inside z.property)
    let cell (i : Fin p) (z : P) := (sym (orient i)).move z.val+v i
    have member (i : Fin p) (z : P) : cell i z∈copy P (sym (orient i)) (v i) :=
      mem_image.mpr ⟨z.val,z.property,rfl⟩
    let f (w : Fin p × P) := locate (cell w.1 w.2) (fits _ (member ..))
    have inject : Function.Injective f := by
      rintro ⟨i,z⟩ ⟨j,w⟩ eq
      have same := congrArg coord eq
      change coord (locate (cell i z) (fits i (member i z))) =
        coord (locate (cell j w) (fits j (member j w))) at same
      simp only [located] at same
      by_cases ij : i=j
      · subst j
        have zz : z=w := Subtype.ext (move_inj _ (add_right_cancel same))
        rw [zz]
      · have inter := mem_inter.mpr ⟨member i z,same ▸ member j w⟩
        rw [apart i j ij] at inter
        simp at inter
    have surj : Function.Surjective f := by
      intro b
      obtain ⟨i,mem⟩ := fills _ (coord_mem b)
      obtain ⟨a,ha,eq⟩ := mem_image.mp mem
      refine ⟨(i,⟨a,ha⟩),coord_inj p ?_⟩
      exact (located (cell i ⟨a,ha⟩) (fits i (member i ⟨a,ha⟩))).trans eq
    let e := Equiv.ofBijective f ⟨inject,surj⟩
    refine tiling_determinant hp P mass (bounds_of_board inside) noRow noCol place
      (fun z => located z.val (inside z.property)) (fun h => boardMove (sym h))
      (fun z => by rw [identity]; rfl)
      (fun h g z => by rw [comp]; exact board_comp ..)
      (fun h => (sym h).move) ?_ orient (fun i => v i-origin p (sym (orient i))) e ?_
    · intro h u w
      rw [board_formula,board_formula,←linear_sub]
      abel
    · intro i z
      change coord (locate (cell i z) (fits i (member i z))) - _ = _
      rw [located (cell i z) (fits i (member i z)),board_formula]
      dsimp only [place,cell]
      rw [located z.val (inside z.property)]
      abel
  intro p hp h2 P pat hNonbar m0 v0 hfits0 hapart0 hfills0 hNoSwap0 _hNoId0
  have row : ∀ y, P ≠ rowBar p y := fun y he => hNonbar (Or.inl ⟨y, he⟩)
  have col : ∀ x, P ≠ columnBar p x := fun x he => hNonbar (Or.inr ⟨x, he⟩)
  let i0 : Fin p := ⟨0, hp.pos⟩
  let fx := (m0 i0).negx
  let fy := (m0 i0).negy
  let flip : Cell → Cell := fun z =>
    (if fx then (p : ℤ) - 1 - z.1 else z.1,
     if fy then (p : ℤ) - 1 - z.2 else z.2)
  have flipFlip (z : Cell) : flip (flip z) = z := by
    rcases z with ⟨x,y⟩
    cases hx : fx <;> cases hy : fy <;> apply Prod.ext <;>
      simp [flip,hx,hy] <;> ring
  have flipInj : Function.Injective flip := Function.LeftInverse.injective flipFlip
  have flipBoard (z : Cell) (hz : z ∈ board p) : flip z ∈ board p := by
    have hz' := point_bounds hz
    have hx : 0 ≤ (flip z).1 ∧ (flip z).1 < (p : ℤ) := by
      cases hc : fx <;> simp [flip,hc] <;> omega
    have hy : 0 ≤ (flip z).2 ∧ (flip z).2 < (p : ℤ) := by
      cases hc : fy <;> simp [flip,hc] <;> omega
    exact mem_image.mpr ⟨((flip z).1.toNat, (flip z).2.toNat),
      mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩,
      Prod.ext (by omega) (by omega)⟩
  let m : Fin p → Motion := fun i =>
    ⟨false, fx.xor (m0 i).negx, fy.xor (m0 i).negy⟩
  let v : Fin p → Cell := fun i => flip (v0 i)
  have hNoSwap : ∀ i, (m i).swap = false := fun _ => rfl
  have hHasId : ∃ i, m i = ⟨false,false,false⟩ := by
    refine ⟨i0, ?_⟩
    change Motion.mk false (fx.xor fx) (fy.xor fy) = _
    cases hx : fx <;> cases hy : fy <;> simp [hx,hy]
  have hcopy (i : Fin p) : (copy P (m0 i) (v0 i)).image flip = copy P (m i) (v i) := by
    simp only [copy, Finset.image_image]
    apply congrArg (fun f : Cell → Cell => P.image f)
    funext z
    have hs := hNoSwap0 i
    cases hx : fx <;> cases hy : fy <;>
      cases hnx : (m0 i).negx <;> cases hny : (m0 i).negy <;>
      apply Prod.ext <;>
      simp [Function.comp_def,m,v,flip,Motion.move,hs,hx,hy,hnx,hny] <;> ring
  have hfits (i : Fin p) : copy P (m i) (v i) ⊆ board p := by
    rw [← hcopy i]
    intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact flipBoard a (hfits0 i ha)
  have hapart (i j : Fin p) (hne : i ≠ j) :
      copy P (m i) (v i) ∩ copy P (m j) (v j) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨hi,hj⟩ := mem_inter.mp hz
    rw [← hcopy i] at hi
    rw [← hcopy j] at hj
    obtain ⟨a,ha,ha'⟩ := mem_image.mp hi
    obtain ⟨b,hb,hb'⟩ := mem_image.mp hj
    have hab := flipInj (ha'.trans hb'.symm)
    rw [← hab] at hb
    have h := mem_inter.mpr ⟨ha,hb⟩
    rw [hapart0 i j hne] at h
    simpa using h
  have hfills (z : Cell) (hz : z ∈ board p) : ∃ i, z ∈ copy P (m i) (v i) := by
    obtain ⟨i,hi⟩ := hfills0 (flip z) (flipBoard z hz)
    refine ⟨i, ?_⟩
    rw [← hcopy i]
    exact mem_image.mpr ⟨flip z,hi,flipFlip z⟩
  have hdet (G : Type) [Group G] [Fintype G] [DecidableEq G] (s : G → Motion)
      (hs1 : s 1 = ⟨false,false,false⟩)
      (hsm : ∀ h g, s (h*g) = composeMotion (s h) (s g))
      (mg : Fin p → G) (vg : Fin p → Cell)
      (fits : ∀ i, copy P (s (mg i)) (vg i) ⊆ board p)
      (apart : ∀ i j, i ≠ j → copy P (s (mg i)) (vg i) ∩ copy P (s (mg j)) (vg j) = ∅)
      (fills : ∀ z, z ∈ board p → ∃ i, z ∈ copy P (s (mg i)) (vg i)) :
      (p : ℤ)^2 ∣ Matrix.det (fun h j : G =>
        ((univ.filter (fun i : Fin p => h * mg i = j)).card : ℤ)) :=
    official_counts hp P pat.1 pat.2.1 row col s hs1 hsm mg vg fits apart fills
  have hOdd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have hNotDvdSmall : ∀ x : ℤ, -(p : ℤ) < x → x < (p : ℤ) → x % 2 ≠ 0 → ¬((p : ℤ) ∣ x) := by
    intro x hxlo hxhi hxodd hdvd
    have hxne : x ≠ 0 := fun h0 => hxodd (by simp [h0])
    have hle : p ≤ x.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr hxne) (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd))
    omega
  by_cases hAllId : ∀ i, m i = ⟨false, false, false⟩
  · let s1 : Unit → Motion := fun _ => ⟨false, false, false⟩
    have hs1_1 : s1 1 = ⟨false, false, false⟩ := rfl
    have hs1_mul : ∀ h g : Unit, s1 (h * g) =
        ⟨(s1 h).swap.xor (s1 g).swap,
         (s1 h).negx.xor (if (s1 h).swap then (s1 g).negy else (s1 g).negx),
         (s1 h).negy.xor (if (s1 h).swap then (s1 g).negx else (s1 g).negy)⟩ := fun _ _ => rfl
    let M1 : Matrix Unit Unit ℤ := fun h j => ((univ.filter (fun i : Fin p => h * () = j)).card : ℤ)
    have hdvd : (p : ℤ) ^ 2 ∣ M1.det := hdet Unit s1 hs1_1 hs1_mul (fun _ => ()) v
      (fun i => by simpa [s1, hAllId i] using hfits i)
      (fun i j hij => by simpa [s1, hAllId i, hAllId j] using hapart i j hij)
      (fun z hz => by obtain ⟨i, hi⟩ := hfills z hz; exact ⟨i, by simpa [s1, hAllId i] using hi⟩)
    have hdet1 : M1.det = (p : ℤ) := by
      rw [Matrix.det_unique]
      simp [M1, Finset.card_univ]
    rw [hdet1] at hdvd
    have hle : (p : ℤ) ^ 2 ≤ (p : ℤ) := Int.le_of_dvd (by omega) hdvd
    nlinarith
  · have hZ2Case : ∀ (fx fy : Bool),
        (∀ i, m i = ⟨false, false, false⟩ ∨ m i = ⟨false, fx, fy⟩) → False := by
      intro fx fy hsub
      let G2 := Multiplicative (ZMod 2)
      let g1 : G2 := Multiplicative.ofAdd 1
      let s2 : G2 → Motion := fun g =>
        if g = 1 then ⟨false, false, false⟩ else ⟨false, fx, fy⟩
      have hs2_1 : s2 1 = ⟨false, false, false⟩ := by simp [s2]
      have hs2_mul : ∀ h g : G2, s2 (h * g) =
          ⟨(s2 h).swap.xor (s2 g).swap,
           (s2 h).negx.xor (if (s2 h).swap then (s2 g).negy else (s2 g).negx),
           (s2 h).negy.xor (if (s2 h).swap then (s2 g).negx else (s2 g).negy)⟩ := by
        intro h g
        have h1 : h = 1 ∨ h = g1 := by
          change h.toAdd = 0 ∨ h.toAdd = 1
          fin_cases h <;> decide
        have h2' : g = 1 ∨ g = g1 := by
          change g.toAdd = 0 ∨ g.toAdd = 1
          fin_cases g <;> decide
        have hg1_ne : g1 ≠ 1 := by decide
        have hg1_sq : g1 * g1 = 1 := by decide
        rcases h1 with rfl | rfl <;> rcases h2' with rfl | rfl <;>
          simp [s2, hg1_ne, hg1_sq]
      let m2 : Fin p → G2 := fun i =>
        if m i = ⟨false, false, false⟩ then 1 else g1
      have hm2_eq : ∀ i, s2 (m2 i) = m i := by
        intro i
        have hg1_ne : g1 ≠ 1 := by decide
        rcases hsub i with hi | hi
        · simp [m2, s2, hi]
        · by_cases hid : m i = ⟨false, false, false⟩
          · simp [m2, s2, hid]
          · simp [m2, s2, hi, hg1_ne]
      let M2 : Matrix G2 G2 ℤ := fun h j => ((univ.filter (fun i : Fin p => h * m2 i = j)).card : ℤ)
      have hdvd : (p : ℤ) ^ 2 ∣ M2.det := hdet G2 s2 hs2_1 hs2_mul m2 v
        (fun i => by simpa [hm2_eq i] using hfits i)
        (fun i j hij => by simpa [hm2_eq i, hm2_eq j] using hapart i j hij)
        (fun z hz => by obtain ⟨i, hi⟩ := hfills z hz; exact ⟨i, by simpa [hm2_eq i] using hi⟩)
      let c0 : ℕ := (univ.filter (fun i : Fin p => m2 i = 1)).card
      let c1 : ℕ := (univ.filter (fun i : Fin p => m2 i = g1)).card
      have hc_sum : c0 + c1 = p := by
        have hdisj : Disjoint (univ.filter (fun i : Fin p => m2 i = 1))
            (univ.filter (fun i : Fin p => m2 i = g1)) := by
          rw [Finset.disjoint_filter]
          intro i _ h0 h1
          rw [h0] at h1
          exact absurd h1 (by decide)
        have hunion : univ.filter (fun i : Fin p => m2 i = 1) ∪
            univ.filter (fun i : Fin p => m2 i = g1) = univ := by
          ext i
          simp only [mem_union, mem_filter, mem_univ, true_and, iff_true]
          dsimp [m2]; split_ifs <;> simp
        have hcard := Finset.card_union_of_disjoint hdisj
        rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard
        exact hcard.symm
      have hc0_pos : 0 < c0 := by
        obtain ⟨i0, hi0⟩ := hHasId
        exact Finset.card_pos.mpr ⟨i0, mem_filter.mpr ⟨mem_univ _, by simp [m2, hi0]⟩⟩
      have hc1_pos : 0 < c1 := by
        have hex : ∃ i, m i ≠ ⟨false, false, false⟩ := not_forall.mp hAllId
        obtain ⟨i1, hi1⟩ := hex
        exact Finset.card_pos.mpr ⟨i1, mem_filter.mpr ⟨mem_univ _, by simp [m2, hi1]⟩⟩
      let eqv2 : Fin 2 ≃ G2 :=
        { toFun := fun k => if k = 0 then 1 else g1
          invFun := fun g => if g = 1 then 0 else 1
          left_inv := fun k => by fin_cases k <;> rfl
          right_inv := fun g => by fin_cases g <;> rfl }
      have hdet2 : M2.det = ((c0 : ℤ) + c1) * ((c0 : ℤ) - c1) := by
        rw [← Matrix.det_reindex_self eqv2.symm M2, Matrix.det_fin_two]
        have hentry2 : ∀ a b : Fin 2,
            Matrix.reindex eqv2.symm eqv2.symm M2 a b =
            ((univ.filter (fun i : Fin p => m2 i = (eqv2 a)⁻¹ * eqv2 b)).card : ℤ) := by
          intro a b
          change ((univ.filter (fun i : Fin p => eqv2 a * m2 i = eqv2 b)).card : ℤ) = _
          congr 1; congr 1; ext i
          simp only [mem_filter, mem_univ, true_and, eq_inv_mul_iff_mul_eq]
        have h00 : Matrix.reindex eqv2.symm eqv2.symm M2 0 0 = (c0 : ℤ) := by
          rw [hentry2]
          have hinv : (eqv2 0)⁻¹ * eqv2 0 = 1 := by decide
          rw [hinv]
        have h01 : Matrix.reindex eqv2.symm eqv2.symm M2 0 1 = (c1 : ℤ) := by
          rw [hentry2]
          have hinv : (eqv2 0)⁻¹ * eqv2 1 = g1 := by decide
          rw [hinv]
        have h10 : Matrix.reindex eqv2.symm eqv2.symm M2 1 0 = (c1 : ℤ) := by
          rw [hentry2]
          have hinv : (eqv2 1)⁻¹ * eqv2 0 = g1 := by decide
          rw [hinv]
        have h11 : Matrix.reindex eqv2.symm eqv2.symm M2 1 1 = (c0 : ℤ) := by
          rw [hentry2]
          have hinv : (eqv2 1)⁻¹ * eqv2 1 = 1 := by decide
          rw [hinv]
        rw [h00, h01, h10, h11]; ring
      rw [hdet2, show (c0 : ℤ) + c1 = p by exact_mod_cast hc_sum] at hdvd
      have hdvd_diff : (p : ℤ) ∣ (c0 : ℤ) - c1 := by
        rw [sq] at hdvd
        exact Int.dvd_of_mul_dvd_mul_left (by omega) hdvd
      exact hNotDvdSmall ((c0 : ℤ) - c1) (by omega) (by omega) (by omega) hdvd_diff
    by_cases hnx : ∀ i, (m i).negx = false
    · exact hZ2Case false true (fun i => by
        have hs := hNoSwap i; have hx := hnx i
        rcases hmi : m i with ⟨sw, nx, ny⟩
        rw [hmi] at hs hx; dsimp at hs hx; subst hs hx
        cases ny <;> simp)
    · by_cases hny : ∀ i, (m i).negy = false
      · exact hZ2Case true false (fun i => by
          have hs := hNoSwap i; have hy := hny i
          rcases hmi : m i with ⟨sw, nx, ny⟩
          rw [hmi] at hs hy; dsimp at hs hy; subst hs hy
          cases nx <;> simp)
      · by_cases hneq : ∀ i, (m i).negx = (m i).negy
        · exact hZ2Case true true (fun i => by
            have hs := hNoSwap i; have he := hneq i
            rcases hmi : m i with ⟨sw, nx, ny⟩
            rw [hmi] at hs he; dsimp at hs he; subst hs he
            cases nx <;> simp)
        · obtain ⟨inx, hinx⟩ := not_forall.mp hnx
          obtain ⟨iny, hiny⟩ := not_forall.mp hny
          obtain ⟨ineq, hineq⟩ := not_forall.mp hneq
          let G4 := Multiplicative (ZMod 2 × ZMod 2)
          let g00 : G4 := Multiplicative.ofAdd (0, 0)
          let g10 : G4 := Multiplicative.ofAdd (1, 0)
          let g01 : G4 := Multiplicative.ofAdd (0, 1)
          let g11 : G4 := Multiplicative.ofAdd (1, 1)
          let s4 : G4 → Motion := fun g =>
            ⟨false, decide (g.toAdd.1 = 1), decide (g.toAdd.2 = 1)⟩
          have hs4_1 : s4 1 = ⟨false, false, false⟩ := s4_hom.1
          have hs4_mul : ∀ h g : G4, s4 (h * g) =
              ⟨(s4 h).swap.xor (s4 g).swap,
               (s4 h).negx.xor (if (s4 h).swap then (s4 g).negy else (s4 g).negx),
               (s4 h).negy.xor (if (s4 h).swap then (s4 g).negx else (s4 g).negy)⟩ := s4_hom.2
          let m4 : Fin p → G4 := fun i =>
            Multiplicative.ofAdd (if (m i).negx then 1 else 0, if (m i).negy then 1 else 0)
          have hm4_eq : ∀ i, s4 (m4 i) = m i := by
            intro i
            have hs := hNoSwap i
            rcases hmi : m i with ⟨sw, nx, ny⟩
            rw [hmi] at hs; dsimp at hs; subst hs
            cases nx <;> cases ny <;> simp [m4, s4, hmi]
          let M4 : Matrix G4 G4 ℤ := fun h j => ((univ.filter (fun i : Fin p => h * m4 i = j)).card : ℤ)
          have hdvd : (p : ℤ) ^ 2 ∣ M4.det := hdet G4 s4 hs4_1 hs4_mul m4 v
            (fun i => by simpa [hm4_eq i] using hfits i)
            (fun i j hij => by simpa [hm4_eq i, hm4_eq j] using hapart i j hij)
            (fun z hz => by obtain ⟨i, hi⟩ := hfills z hz; exact ⟨i, by simpa [hm4_eq i] using hi⟩)
          let c00 : ℕ := (univ.filter (fun i : Fin p => m4 i = g00)).card
          let c10 : ℕ := (univ.filter (fun i : Fin p => m4 i = g10)).card
          let c01 : ℕ := (univ.filter (fun i : Fin p => m4 i = g01)).card
          let c11 : ℕ := (univ.filter (fun i : Fin p => m4 i = g11)).card
          have hc_sum : c00 + c10 + c01 + c11 = p := by
            have hpart : (univ : Finset (Fin p)).card =
                ∑ g ∈ (univ : Finset G4), (univ.filter (fun i : Fin p => m4 i = g)).card :=
              Finset.card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
            have huniv4 : (univ : Finset G4) = {g00, g10, g01, g11} := by decide
            rw [huniv4, Finset.card_univ, Fintype.card_fin] at hpart
            have hsum4 : (∑ g ∈ ({g00, g10, g01, g11} : Finset G4),
                (univ.filter (fun i : Fin p => m4 i = g)).card) = c00 + c10 + c01 + c11 := by
              rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
                  Finset.sum_insert (by decide), Finset.sum_singleton]
              dsimp [c00, c10, c01, c11]; omega
            omega
          have hc00_pos : 0 < c00 := by
            obtain ⟨i0, hi0⟩ := hHasId
            exact Finset.card_pos.mpr ⟨i0, mem_filter.mpr ⟨mem_univ _, by simp [m4, g00, hi0]⟩⟩
          have hnx_pos : 0 < c10 + c11 := by
            have hmem : inx ∈ univ.filter (fun i : Fin p => m4 i = g10) ∪
                univ.filter (fun i : Fin p => m4 i = g11) := by
              simp only [mem_union, mem_filter, mem_univ, true_and]
              cases hx : (m inx).negx
              · exact absurd hx hinx
              · cases hy : (m inx).negy <;> simp [m4, g10, g11, hx, hy]
            have hc := Finset.card_union_le (univ.filter (fun i : Fin p => m4 i = g10))
                (univ.filter (fun i : Fin p => m4 i = g11))
            have hpos := Finset.card_pos.mpr ⟨inx, hmem⟩
            dsimp [c10, c11]; omega
          have hny_pos : 0 < c01 + c11 := by
            have hmem : iny ∈ univ.filter (fun i : Fin p => m4 i = g01) ∪
                univ.filter (fun i : Fin p => m4 i = g11) := by
              simp only [mem_union, mem_filter, mem_univ, true_and]
              cases hy : (m iny).negy
              · exact absurd hy hiny
              · cases hx : (m iny).negx <;> simp [m4, g01, g11, hx, hy]
            have hc := Finset.card_union_le (univ.filter (fun i : Fin p => m4 i = g01))
                (univ.filter (fun i : Fin p => m4 i = g11))
            have hpos := Finset.card_pos.mpr ⟨iny, hmem⟩
            dsimp [c01, c11]; omega
          have hneq_pos : 0 < c10 + c01 := by
            have hmem : ineq ∈ univ.filter (fun i : Fin p => m4 i = g10) ∪
                univ.filter (fun i : Fin p => m4 i = g01) := by
              simp only [mem_union, mem_filter, mem_univ, true_and]
              cases hx : (m ineq).negx <;> cases hy : (m ineq).negy
              · exact absurd (hx.trans hy.symm) hineq
              · right; simp [m4, g01, hx, hy]
              · left; simp [m4, g10, hx, hy]
              · exact absurd (hx.trans hy.symm) hineq
            have hc := Finset.card_union_le (univ.filter (fun i : Fin p => m4 i = g10))
                (univ.filter (fun i : Fin p => m4 i = g01))
            have hpos := Finset.card_pos.mpr ⟨ineq, hmem⟩
            dsimp [c10, c01]; omega
          let eqv4 : Fin 4 ≃ G4 :=
            { toFun := fun k => match k with | 0 => g00 | 1 => g10 | 2 => g01 | 3 => g11
              invFun := fun g =>
                if g = g00 then 0 else if g = g10 then 1 else if g = g01 then 2 else 3
              left_inv := fun k => by fin_cases k <;> rfl
              right_inv := fun g => by fin_cases g <;> rfl }
          have hdet4 : M4.det =
              ((c00 : ℤ) + c10 + c01 + c11) * ((c00 : ℤ) - c10 + c01 - c11) *
              ((c00 : ℤ) + c10 - c01 - c11) * ((c00 : ℤ) - c10 - c01 + c11) := by
            rw [← Matrix.det_reindex_self eqv4.symm M4]
            have hentry : ∀ a b : Fin 4,
                Matrix.reindex eqv4.symm eqv4.symm M4 a b =
                ((univ.filter (fun i : Fin p => m4 i = (eqv4 a)⁻¹ * eqv4 b)).card : ℤ) := by
              intro a b
              change ((univ.filter (fun i : Fin p => eqv4 a * m4 i = eqv4 b)).card : ℤ) = _
              congr 1; congr 1; ext i
              simp only [mem_filter, mem_univ, true_and, eq_inv_mul_iff_mul_eq]
            have hmat : Matrix.reindex eqv4.symm eqv4.symm M4 =
                !![(c00 : ℤ), (c10 : ℤ), (c01 : ℤ), (c11 : ℤ);
                   (c10 : ℤ), (c00 : ℤ), (c11 : ℤ), (c01 : ℤ);
                   (c01 : ℤ), (c11 : ℤ), (c00 : ℤ), (c10 : ℤ);
                   (c11 : ℤ), (c01 : ℤ), (c10 : ℤ), (c00 : ℤ)] := by
              ext a b
              rw [hentry a b]
              fin_cases a <;> fin_cases b <;>
                exact congrArg (fun g : G4 => ((univ.filter (fun i : Fin p => m4 i = g)).card : ℤ)) (by
                  decide)
            rw [hmat]
            exact det_V4 c00 c10 c01 c11
          rw [hdet4, show (c00 : ℤ) + c10 + c01 + c11 = p by exact_mod_cast hc_sum] at hdvd
          have hdvd3 : (p : ℤ) ∣ ((c00 : ℤ) - c10 + c01 - c11) *
              ((c00 : ℤ) + c10 - c01 - c11) * ((c00 : ℤ) - c10 - c01 + c11) := by
            rw [sq] at hdvd
            have hre : (p : ℤ) * (((c00 : ℤ) - c10 + c01 - c11) *
                ((c00 : ℤ) + c10 - c01 - c11) * ((c00 : ℤ) - c10 - c01 + c11)) =
                (p : ℤ) * ((c00 : ℤ) - c10 + c01 - c11) *
                ((c00 : ℤ) + c10 - c01 - c11) * ((c00 : ℤ) - c10 - c01 + c11) := by ring
            rw [← hre] at hdvd
            exact Int.dvd_of_mul_dvd_mul_left (by omega) hdvd
          have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          rcases hp_int.dvd_or_dvd hdvd3 with h12 | h3
          · rcases hp_int.dvd_or_dvd h12 with h1 | h2'
            · exact hNotDvdSmall _ (by omega) (by omega) (by omega) h1
            · exact hNotDvdSmall _ (by omega) (by omega) (by omega) h2'
          · exact hNotDvdSmall _ (by omega) (by omega) (by omega) h3

end A363381NoSwap

theorem OMA.solution : OMA.R_oeis_a363381_R2_H2_R1.H1 :=
  A363381NoSwap.solution_impl
