import OMAReductions.R_Green28_green_28_R2_H2_R1

-- Reduction Green28.green_28.R2.H2.R1.H2.R1 of step Green28.green_28.R2.H2.R1.H2
-- Credit: @minimumnz

namespace OMA.R_Green28_green_28_R2_H2_R1_H2_R1
open Finset Polynomial OMA.R_Green28_green_28_R2_H2_R1

/- If the factors are not binary, they share a fractional index t.
Each sum in row t or column t then needs another representation.
Delete one cell per such sum. No sum disappears. Also, when the
columns outnumber the other rows, two collisions use the same row,
giving equal nonzero differences on the column side.

Let δ be the smallest nonzero product of two coefficients. If any
cell has weight 1-δ, then a factor has a coefficient this large.
Pair it with each endpoint of the other factor. Both sums must
receive exactly δ from a second cell. Otherwise every cell of
weight δ has two or more companions on its diagonal. -/

/-- Two minimum products whose exponents differ by a full factor degree. -/
def H1 : Prop :=
  ∀ P Q : ℝ[X], P.Monic → Q.Monic →
    (∀ i, 0 ≤ P.coeff i) → (∀ i, 0 ≤ Q.coeff i) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → 6 ≤ P.natDegree →
    P.natDegree < Q.natDegree →
    (∃ k ≤ P.natDegree, (P*Q).reverse.coeff k ≠ (P*Q).coeff k) →
    (∀ i, (P*Q).coeff i = 0 ∨ (P*Q).coeff i = 1) →
    4 ≤ P.support.card →
    (∃ n, ∃ z : ℂ, aeval z (minpoly ℚ (P.coeff n)) = 0 ∧ z.im ≠ 0) →

    let A := P.support
    let B := Q.support
    let rep := fun S T : Finset ℕ => ∃ t ∈ S, ∃ k ∈ S, k ≠ t ∧
      ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ ∃ u ∈ T, ∃ v ∈ T, t+x=k+u ∧ t+y=k+v
    ((A ×ˢ B).image (fun p => p.1+p.2)).card + (A ∪ B).card ≤ A.card * B.card →
    (A.card ≤ B.card → rep A B) → (B.card ≤ A.card → rep B A) →
    ∀ δ : ℝ, 0 < δ → 4 * δ ≤ 1 →
    (∀ i ∈ A, ∀ j ∈ B, δ ≤ P.coeff i * Q.coeff j) →
    (∃ i ∈ A, ∃ j ∈ B, P.coeff i * Q.coeff j = δ) →
    (∃ x ∈ A, ∃ y ∈ B, ∃ u ∈ A, ∃ v ∈ B,
       P.coeff x * Q.coeff y = δ ∧ P.coeff u * Q.coeff v = δ ∧
       ((P.coeff (x+y) + δ = 1 ∧ x+y+Q.natDegree=u+v) ∨
        (Q.coeff (x+y) + δ = 1 ∧ x+y+P.natDegree=u+v))) →
    ∀ i, P.coeff i = 0 ∨ P.coeff i = 1

/-- Every minimum product lies on a diagonal of multiplicity at least three. -/
def H2 : Prop :=
  ∀ P Q : ℝ[X], P.Monic → Q.Monic →
    (∀ i, 0 ≤ P.coeff i) → (∀ i, 0 ≤ Q.coeff i) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → 6 ≤ P.natDegree →
    P.natDegree < Q.natDegree →
    (∃ k ≤ P.natDegree, (P*Q).reverse.coeff k ≠ (P*Q).coeff k) →
    (∀ i, (P*Q).coeff i = 0 ∨ (P*Q).coeff i = 1) →
    4 ≤ P.support.card →
    (∃ n, ∃ z : ℂ, aeval z (minpoly ℚ (P.coeff n)) = 0 ∧ z.im ≠ 0) →

    let A := P.support
    let B := Q.support
    let rep := fun S T : Finset ℕ => ∃ t ∈ S, ∃ k ∈ S, k ≠ t ∧
      ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ ∃ u ∈ T, ∃ v ∈ T, t+x=k+u ∧ t+y=k+v
    ((A ×ˢ B).image (fun p => p.1+p.2)).card + (A ∪ B).card ≤ A.card * B.card →
    (A.card ≤ B.card → rep A B) → (B.card ≤ A.card → rep B A) →
    ∀ δ : ℝ, 0 < δ → 4 * δ ≤ 1 →
    (∀ i ∈ A, ∀ j ∈ B, δ ≤ P.coeff i * Q.coeff j) →
    (∃ i ∈ A, ∃ j ∈ B, P.coeff i * Q.coeff j = δ) →
    (∀ i ∈ A, ∀ j ∈ B, P.coeff i * Q.coeff j = δ →
       ∃ k ∈ A, ∃ l ∈ B, ∃ u ∈ A, ∃ v ∈ B,
         k ≠ i ∧ u ≠ i ∧ u ≠ k ∧ k+l=i+j ∧ u+v=i+j) →
    ∀ i, P.coeff i = 0 ∨ P.coeff i = 1


lemma other_pair {P Q : ℝ[X]} (hp : ∀ n, 0 ≤ P.coeff n)
    (hq : ∀ n, 0 ≤ Q.coeff n) (hR : ∀ n, (P*Q).coeff n = 0 ∨ (P*Q).coeff n = 1)
    {i j : ℕ} (hi : i ∈ P.support) (hj : j ∈ Q.support)
    (hlt : P.coeff i * Q.coeff j < 1) :
    ∃ k ∈ P.support, ∃ l ∈ Q.support, k ≠ i ∧ k+l = i+j := by
  by_contra! no
  have eq : (P*Q).coeff (i+j) = P.coeff i * Q.coeff j := by
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (i,j)]
    · rintro ⟨k,l⟩ hmem ne
      have e : k+l=i+j := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
      by_cases hk : k ∈ P.support
      · by_cases hl : l ∈ Q.support
        · have : k ≠ i := by intro he; exact ne (Prod.ext he (show l=j by omega))
          exact (no k hk l hl this e).elim
        · simp only [Polynomial.mem_support_iff,not_not] at hl
          simp [hl]
      · simp only [Polynomial.mem_support_iff,not_not] at hk
        simp [hk]
    · intro h
      exact (h (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim
  have nz := mul_pos (lt_of_le_of_ne (hp i) (Polynomial.mem_support_iff.mp hi).symm)
    (lt_of_le_of_ne (hq j) (Polynomial.mem_support_iff.mp hj).symm)
  rcases hR (i+j) with h|h <;> linarith

lemma repeated {A B : Finset ℕ} {t : ℕ} (ht : t ∈ A) (le : A.card ≤ B.card)
    (alt : ∀ j ∈ B, ∃ k ∈ A, ∃ l ∈ B, k ≠ t ∧ k+l=t+j) :
    ∃ k ∈ A, k ≠ t ∧ ∃ x ∈ B, ∃ y ∈ B, x ≠ y ∧
      ∃ u ∈ B, ∃ v ∈ B, t+x=k+u ∧ t+y=k+v := by
  classical
  have ex (j : ℕ) : ∃ k, j ∈ B → k ∈ A ∧ ∃ l ∈ B, k ≠ t ∧ k+l=t+j := by
    by_cases h : j ∈ B
    · obtain ⟨k,hk,rest⟩ := alt j h
      exact ⟨k,fun _ => ⟨hk,rest⟩⟩
    · exact ⟨0,fun hj => (h hj).elim⟩
  choose f hf using ex
  have maps : Set.MapsTo f B (A.erase t) := by
    intro j hj
    obtain ⟨hk,l,hl,ne,_⟩ := hf j hj
    exact mem_erase.mpr ⟨ne,hk⟩
  obtain ⟨x,hx,y,hy,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    ((card_erase_lt_of_mem ht).trans_le le) maps
  obtain ⟨hk,u,hu,nk,e⟩ := hf x hx
  obtain ⟨_,v,hv,_,e'⟩ := hf y hy
  exact ⟨f x,hk,nk,x,hx,y,hy,ne,u,hu,v,hv,e.symm,by rw [eq,e']⟩

lemma loss {A B : Finset ℕ} {t : ℕ} (ha : t ∈ A) (hb : t ∈ B)
    (alt : ∀ i ∈ A, ∀ j ∈ B, i=t ∨ j=t → ∃ k ∈ A, ∃ l ∈ B, k ≠ i ∧ k+l=i+j) :
    ((A ×ˢ B).image (fun p => p.1+p.2)).card + (A ∪ B).card ≤ A.card * B.card := by
  let s : ℕ × ℕ → ℕ := fun p => p.1+p.2
  let pick : ℕ → ℕ × ℕ := fun x => if x ∈ B then (t,x) else (x,t)
  let del := (A ∪ B).image pick
  have val (x : ℕ) : s (pick x) = t+x := by
    unfold pick s
    split <;> simp [add_comm]
  have inj : Function.Injective pick := by
    intro x y eq
    exact Nat.add_left_cancel ((val x).symm.trans ((congrArg s eq).trans (val y)))
  have sub : del ⊆ A ×ˢ B := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    unfold pick
    split
    · exact mem_product.mpr ⟨ha,by assumption⟩
    · exact mem_product.mpr ⟨(mem_union.mp hx).resolve_right (by assumption),hb⟩
  have cover : (A ×ˢ B).image s ⊆ ((A ×ˢ B) \ del).image s := by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    by_cases hd : p ∈ del
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hd
      have edge : (pick x).1=t ∨ (pick x).2=t := by unfold pick; split <;> simp
      obtain ⟨hi,hj⟩ := mem_product.mp hp
      obtain ⟨k,hk,l,hl,ne,e⟩ := alt _ hi _ hj edge
      refine mem_image.mpr ⟨(k,l),mem_sdiff.mpr ⟨mem_product.mpr ⟨hk,hl⟩,?_⟩,e⟩
      intro h
      obtain ⟨y,_,ey⟩ := mem_image.mp h
      have he : s (pick y) = s (pick x) := (congrArg s ey).trans e
      rw [val,val] at he
      have := Nat.add_left_cancel he
      subst y
      exact ne (congrArg Prod.fst ey.symm)
    · exact mem_image.mpr ⟨p,mem_sdiff.mpr ⟨hp,hd⟩,rfl⟩
  have c := (card_le_card cover).trans card_image_le
  have d := card_sdiff_add_card_eq_card sub
  rw [card_product] at d
  have hdel : del.card = (A ∪ B).card := card_image_of_injective _ inj
  rw [← hdel,← d]
  exact Nat.add_le_add_right c _
lemma cap {P Q : ℝ[X]} (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hr : ∀ n, (P*Q).coeff n = 0 ∨ (P*Q).coeff n = 1)
    {i j k l : ℕ} (ne : k ≠ i) (e : k+l=i+j) :
    P.coeff i * Q.coeff j + P.coeff k * Q.coeff l ≤ 1 := by
  have d : (i,j) ≠ (k,l) := fun he => ne (congrArg Prod.fst he.symm)
  have h := GreenFactorBounds.coeff_product_two_lower P Q hp hq (i,j) (k,l) rfl e d
  exact h.trans (by rcases hr (i+j) with f|f <;> rw [f] <;> norm_num)

lemma gap {P Q : ℝ[X]} (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hr : ∀ n, (P*Q).coeff n = 0 ∨ (P*Q).coeff n = 1)
    (q0 : Q.coeff 0 = 1) (mq : Q.Monic)
    {δ : ℝ} (mn : ∀ x ∈ P.support, ∀ y ∈ Q.support, δ ≤ P.coeff x * Q.coeff y)
    {i : ℕ} (hi : i ∈ P.support) (lt : P.coeff i < 1) (high : 1-δ ≤ P.coeff i) :
    P.coeff i + δ = 1 ∧
      ∃ x ∈ P.support, ∃ y ∈ Q.support, ∃ u ∈ P.support, ∃ v ∈ Q.support,
        P.coeff x * Q.coeff y = δ ∧ P.coeff u * Q.coeff v = δ ∧
        x+y=i ∧ x+y+Q.natDegree=u+v := by
  have aux (j : ℕ) (hj : Q.coeff j = 1) :
      P.coeff i + δ = 1 ∧ ∃ x ∈ P.support, ∃ y ∈ Q.support,
        P.coeff x * Q.coeff y = δ ∧ x+y=i+j := by
    obtain ⟨x,hx,y,hy,ne,e⟩ := other_pair hp hq hr hi
      (show j ∈ Q.support from Polynomial.mem_support_iff.mpr (by rw [hj];norm_num))
      (by rw [hj,mul_one]; exact lt)
    have c := cap hp hq hr ne e
    rw [hj,mul_one] at c
    have := mn x hx y hy
    exact ⟨by linarith,x,hx,y,hy,by linarith,e⟩
  obtain ⟨eq,x,hx,y,hy,hxy,xy⟩ := aux 0 q0
  obtain ⟨_,u,hu,v,hv,huv,uv⟩ := aux _ mq.coeff_natDegree
  exact ⟨eq,x,hx,y,hy,u,hu,v,hv,hxy,huv,by omega,by omega⟩

lemma third_pair {P Q : ℝ[X]} (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hr : ∀ n, (P*Q).coeff n = 0 ∨ (P*Q).coeff n = 1)
    {i j k l : ℕ} (hi : i ∈ P.support) (hj : j ∈ Q.support)
    (ne : k ≠ i) (e : k+l=i+j)
    (lt : P.coeff i * Q.coeff j + P.coeff k * Q.coeff l < 1) :
    ∃ u ∈ P.support, ∃ v ∈ Q.support, u ≠ i ∧ u ≠ k ∧ u+v=i+j := by
  by_contra! no
  have hi' := lt_of_le_of_ne (hp i) (Polynomial.mem_support_iff.mp hi).symm
  have hj' := lt_of_le_of_ne (hq j) (Polynomial.mem_support_iff.mp hj).symm
  have pos := (mul_pos hi' hj').trans_le (mul_coeff_le hp hq i j)
  have eq := (hr (i+j)).resolve_left pos.ne'
  rw [Polynomial.coeff_mul] at eq
  have mem : (i,j) ∈ Finset.HasAntidiagonal.antidiagonal (i+j) :=
    Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl
  rw [← Finset.sum_erase_add _ _ mem] at eq
  rw [Finset.sum_eq_single (k,l)] at eq
  · change P.coeff k * Q.coeff l + P.coeff i * Q.coeff j = 1 at eq
    linarith
  · rintro ⟨u,v⟩ hmem diff
    obtain ⟨diff',hmem⟩ := mem_erase.mp hmem
    have eu : u+v=i+j := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
    have ui : u ≠ i := fun h => diff' (Prod.ext h (show v=j by omega))
    have uk : u ≠ k := fun h => diff (Prod.ext h (show v=l by omega))
    by_cases hu : P.coeff u = 0
    · simp [hu]
    have hv : Q.coeff v = 0 := by
      by_contra hv
      exact no u (Polynomial.mem_support_iff.mpr hu) v (Polynomial.mem_support_iff.mpr hv) ui uk eu
    simp [hv]
  · intro h
    exact (h (mem_erase.mpr ⟨fun d => ne (congrArg Prod.fst d),
      Finset.HasAntidiagonal.mem_antidiagonal.mpr e⟩)).elim
theorem main : H1 → H2 → OMA.R_Green28_green_28_R2_H2_R1.H2 := by
  intro tight triple P Q mp mq hp hq p0 q0 d le rev hr size alg
  by_cases done : ∀ i, P.coeff i = 0 ∨ P.coeff i = 1
  · exact done
  have common : ∃ t, t ≠ 0 ∧ P.coeff t * Q.coeff t ≠ 0 := by
    by_contra! no
    exact done (zero_one_of_disjoint mp mq hp hq p0 q0 hr no)
  obtain ⟨t,tn,nz⟩ := common
  have pt : t ∈ P.support := Polynomial.mem_support_iff.mpr (left_ne_zero_of_mul nz)
  have qt : t ∈ Q.support := Polynomial.mem_support_iff.mpr (right_ne_zero_of_mul nz)
  have posp := lt_of_le_of_ne (hp t) (left_ne_zero_of_mul nz).symm
  have posq := lt_of_le_of_ne (hq t) (right_ne_zero_of_mul nz).symm
  have edge := cap hp hq hr (Ne.symm tn) (show 0+t=t+0 by omega)
  rw [p0,q0,mul_one,one_mul] at edge
  have hrev : ∀ n, (Q * P).coeff n = 0 ∨ (Q * P).coeff n = 1 := by rw [mul_comm];exact hr
  have cp := coeff_le_one mq hp hq hr
  have cq := coeff_le_one mp hq hp hrev
  have alt : ∀ i ∈ P.support, ∀ j ∈ Q.support, i=t ∨ j=t →
      ∃ k ∈ P.support, ∃ l ∈ Q.support, k ≠ i ∧ k+l=i+j := by
    intro i hi j hj case'
    apply other_pair hp hq hr hi hj
    rcases case' with rfl|rfl
    · nlinarith [mul_le_mul_of_nonneg_left (cq j) (hp i)]
    · nlinarith [mul_le_mul_of_nonneg_right (cp i) (hq j)]
  have small := loss pt qt alt
  let rep := fun S T : Finset ℕ => ∃ t ∈ S, ∃ k ∈ S, k ≠ t ∧
    ∃ x ∈ T, ∃ y ∈ T, x ≠ y ∧ ∃ u ∈ T, ∃ v ∈ T, t+x=k+u ∧ t+y=k+v
  have ab (h : P.support.card ≤ Q.support.card) : rep P.support Q.support :=
    ⟨t,pt,repeated pt h (fun j hj => alt t pt j hj (.inl rfl))⟩
  have ba (h : Q.support.card ≤ P.support.card) : rep Q.support P.support := by
    refine ⟨t,qt,repeated qt h ?_⟩
    intro i hi
    obtain ⟨k,hk,l,hl,ne,e⟩ := alt i hi t qt (.inr rfl)
    exact ⟨l,hl,k,hk,by omega,by omega⟩
  let weight := fun p : ℕ × ℕ => P.coeff p.1 * Q.coeff p.2
  obtain ⟨⟨a,b⟩,hab,minimal⟩ := Finset.exists_min_image (P.support ×ˢ Q.support)
    weight ⟨(t,t),mem_product.mpr ⟨pt,qt⟩⟩
  let δ := P.coeff a * Q.coeff b
  have mn (i : ℕ) (hi : i ∈ P.support) (j : ℕ) (hj : j ∈ Q.support) :
      δ ≤ P.coeff i * Q.coeff j := minimal (i,j) (mem_product.mpr ⟨hi,hj⟩)
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  have pos : 0 < δ := mul_pos
    (lt_of_le_of_ne (hp a) (Polynomial.mem_support_iff.mp ha).symm)
    (lt_of_le_of_ne (hq b) (Polynomial.mem_support_iff.mp hb).symm)
  have quarter : 4*δ ≤ 1 := by
    nlinarith [mn t pt t qt, sq_nonneg (P.coeff t - Q.coeff t)]
  have attained : ∃ i ∈ P.support, ∃ j ∈ Q.support, P.coeff i * Q.coeff j = δ :=
    ⟨a,ha,b,hb,rfl⟩
  have endcase := tight P Q mp mq hp hq p0 q0 d le rev hr size alg small ab ba δ pos quarter mn attained
  apply triple P Q mp mq hp hq p0 q0 d le rev hr size alg small ab ba δ pos quarter mn attained
  intro i hi j hj eq
  obtain ⟨k,hk,l,hl,ne,e⟩ := other_pair hp hq hr hi hj (by linarith)
  rcases (cap hp hq hr ne e).lt_or_eq with lt|exactly
  · obtain ⟨u,hu,v,hv,ui,uk,uv⟩ := third_pair hp hq hr hi hj ne e lt
    exact ⟨k,hk,l,hl,u,hu,v,hv,ne,ui,uk,e,uv⟩
  exfalso
  apply done
  apply endcase
  by_cases pk : P.coeff k < 1
  · have high : 1-δ ≤ P.coeff k := by
      nlinarith [mul_le_mul_of_nonneg_left (cq l) (hp k)]
    obtain ⟨ek,x,hx,y,hy,u,hu,v,hv,xy,uv,hk',gap'⟩ := gap hp hq hr q0 mq mn hk pk high
    exact ⟨x,hx,y,hy,u,hu,v,hv,xy,uv,.inl ⟨by rw [hk',ek],gap'⟩⟩
  · have ek := le_antisymm (cp k) (le_of_not_gt pk)
    rw [ek,one_mul] at exactly
    have mn' (x : ℕ) (hx : x ∈ Q.support) (y : ℕ) (hy : y ∈ P.support) :
        δ ≤ Q.coeff x * P.coeff y := by rw [mul_comm];exact mn y hy x hx
    obtain ⟨el,y,hy,x,hx,v,hv,u,hu,xy,uv,hl',gap'⟩ :=
      gap hq hp hrev p0 mp mn' hl (by linarith) (by linarith)
    exact ⟨x,hx,y,hy,u,hu,v,hv,by rw [mul_comm,xy],by rw [mul_comm,uv],
      .inr ⟨by rw [Nat.add_comm x y,hl',el],by omega⟩⟩

end OMA.R_Green28_green_28_R2_H2_R1_H2_R1
