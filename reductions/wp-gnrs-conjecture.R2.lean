import OMAStatements.S_wp_gnrs_conjecture

-- Credit: @KOTATOYADA
/- Work on the face of the semimetric cone specified by the tight
triangles of the original graph metric. A direction respecting the
equalities and changing slacks in both signs splits the metric.
The support of the slack vector strictly shrinks in both children. -/
namespace OMA.R_wp_gnrs_conjecture_R2
open OMA.S_wp_gnrs_conjecture Finset SimpleGraph

/-- Only rigid arrays are required. The first set of linear forms
enforces symmetry and the second records triangle slacks. -/
def H1 : Prop :=
  ∀ t : ℕ, ∃ c : ℝ, 1 ≤ c ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G → G.Connected →
      ∀ w : Sym2 (Fin n) → ℝ, (∀ e ∈ G.edgeSet, 0 ≤ w e) →
      let L := fun (i : (Fin n × Fin n) ⊕ (Fin n × Fin n × Fin n))
          (d : Fin n → Fin n → ℝ) =>
        Sum.elim (fun p => d p.1 p.2 - d p.2 p.1)
          (fun p => d p.1 p.2.1 + d p.2.1 p.2.2 - d p.1 p.2.2) i
      ∀ d, (∀ i, 0 ≤ L i d) →
        (∀ i, L i (weightedDist G w) = 0 → L i d = 0) →
        (∀ y, (∀ i, L i d = 0 → L i y = 0) →
          (∀ i, 0 ≤ L i y) ∨ (∀ i, L i y ≤ 0)) →
        ∃ f : Fin n → lp (fun _ : ℕ => ℝ) 1, ∀ u v,
          d u v ≤ ‖f u - f v‖ ∧ ‖f u - f v‖ ≤ c * d u v

/-- Weighted direct sum in a single copy of sequence space. -/
def H2 : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    let X := lp (fun _ : ℕ => ℝ) 1
    ∃ J : X → X → X, ∀ x y z w : X,
      ‖J x y - J z w‖ = a * ‖x - z‖ + b * ‖y - w‖

variable {I E : Type} [Fintype I] [AddCommGroup E] [Module ℝ E]

private lemma boundary (L : I → E → ℝ)
    (lin : ∀ i x y t, L i (x + t • y) = L i x + t * L i y)
    (x y : E) (pos : ∀ i, 0 ≤ L i x)
    (flat : ∀ i, L i x = 0 → L i y = 0) (neg : ∃ i, L i y < 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, 0 ≤ L i (x + t • y)) ∧
    (∀ i, L i x = 0 → L i (x + t • y) = 0) ∧
    (univ.filter fun i => 0 < L i (x + t • y)).card <
      (univ.filter fun i => 0 < L i x).card := by
  classical
  let S := univ.filter fun i => L i y < 0
  obtain ⟨k,hk⟩ := neg
  obtain ⟨j,hj,mn⟩ := exists_min_image S (fun i => L i x / (-L i y))
    ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  have jy := (mem_filter.mp hj).2
  have jx : 0 < L j x := (pos j).lt_of_ne (fun h => jy.ne (flat j h.symm))
  let t := L j x / (-L j y)
  have ht : 0 < t := div_pos jx (neg_pos.mpr jy)
  have same : ∀ i, L i x = 0 → L i (x + t • y) = 0 := by
    intro i h
    rw [lin,h,flat i h,mul_zero,add_zero]
  refine ⟨t,ht,?_,same,?_⟩
  · intro i
    rw [lin]
    by_cases h : L i y < 0
    · have q : t * (-L i y) ≤ L i x :=
        (le_div_iff₀ (neg_pos.mpr h)).mp (mn i (mem_filter.mpr ⟨mem_univ _,h⟩))
      linarith
    exact add_nonneg (pos i) (mul_nonneg ht.le (le_of_not_gt h))
  apply card_lt_card
  constructor
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(pos i).lt_of_ne (fun h =>
      (mem_filter.mp hi).2.ne' (same i h.symm))⟩
  intro sub
  have strict := (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ j,jx⟩))).2
  rw [lin] at strict
  have z : t * (-L j y) = L j x := div_mul_cancel₀ _ (neg_pos.mpr jy).ne'
  linarith

private lemma splitCone (L : I → E → ℝ)
    (lin : ∀ i x y t, L i (x + t • y) = L i x + t * L i y)
    (flip : ∀ i y, L i (-y) = -L i y)
    (P : E → Prop)
    (mix : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ u v, P u → P v → P (a • u + b • v))
    (d : E) (hd : ∀ i, 0 ≤ L i d)
    (base : ∀ x, (∀ i, 0 ≤ L i x) → (∀ i, L i d = 0 → L i x = 0) →
      (∀ y, (∀ i, L i x = 0 → L i y = 0) →
        (∀ i, 0 ≤ L i y) ∨ (∀ i, L i y ≤ 0)) → P x) : P d := by
  classical
  suffices aux : ∀ k : ℕ, ∀ x, (univ.filter fun i => 0 < L i x).card = k →
      (∀ i, 0 ≤ L i x) → (∀ i, L i d = 0 → L i x = 0) → P x from
    aux _ d rfl hd (fun _ h => h)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x card hx dx
    by_cases rigid : ∀ y, (∀ i, L i x = 0 → L i y = 0) →
        (∀ i, 0 ≤ L i y) ∨ (∀ i, L i y ≤ 0)
    · exact base x hx dx rigid
    push Not at rigid
    obtain ⟨y,flat,lo,j,hj⟩ := rigid
    obtain ⟨t,ht,pt,zt,ct⟩ := boundary L lin x y hx flat lo
    obtain ⟨s,hs,ps,zs,cs⟩ := boundary L lin x (-y) hx
      (fun i h => by rw [flip,flat i h,neg_zero]) ⟨j,by rw [flip];exact neg_neg_of_pos hj⟩
    have hsum := add_pos hs ht
    have res := mix (s/(s+t)) (t/(s+t)) (div_pos hs hsum).le (div_pos ht hsum).le _ _
      (ih _ (ct.trans_eq card) _ rfl pt (fun i h => zt i (dx i h)))
      (ih _ (cs.trans_eq card) _ rfl ps (fun i h => zs i (dx i h)))
    rw [smul_neg,smul_add,smul_add,smul_neg,smul_smul,smul_smul,
      add_add_add_comm,← add_smul,← add_div,div_self hsum.ne',one_smul,
      show s/(s+t)*t = t/(s+t)*s by ring,add_neg_cancel,add_zero] at res
    exact res


private lemma walkBound {n : ℕ} {G : SimpleGraph (Fin n)} {w : Sym2 (Fin n) → ℝ}
    (hw : ∀ e ∈ G.edgeSet, 0 ≤ w e) {u v} (p : G.Walk u v) :
    weightedDist G w u v ≤ (p.edges.map w).sum := by
  refine ciInf_le ⟨0,?_⟩ p
  rintro _ ⟨q,rfl⟩
  apply List.sum_nonneg
  intro x hx
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hx
  exact hw e (q.edges_subset_edgeSet he)

theorem main : H1 → H2 → type_of% @OMA.S_wp_gnrs_conjecture.main := by
  intro rigid join F closed proper
  obtain ⟨t,H,out⟩ := proper
  obtain ⟨c,hc,embed⟩ := rigid t
  refine ⟨c,hc,?_⟩
  intro n G fg conn w hw
  have minor : ¬ IsMinor (⊤ : SimpleGraph (Fin t)) G := by
    rintro ⟨B,b,d,h,e⟩
    exact out (closed t n H G fg ⟨B,b,d,h,fun i j a => e i j ((SimpleGraph.top_adj i j).mpr a.ne)⟩)
  let D := weightedDist G w
  have rev : ∀ u v, D u v ≤ D v u := by
    intro u v
    let _ : Nonempty (G.Walk v u) := conn v u
    apply le_ciInf
    intro p
    simpa [Walk.edges_reverse,List.map_reverse] using walkBound hw p.reverse
  have tri : ∀ u v z, D u z ≤ D u v + D v z := by
    intro u v z
    let _ : Nonempty (G.Walk u v) := conn u v
    let _ : Nonempty (G.Walk v z) := conn v z
    rw [← sub_le_iff_le_add]
    apply le_ciInf
    intro p
    rw [sub_le_iff_le_add,add_comm,← sub_le_iff_le_add]
    apply le_ciInf
    intro q
    rw [sub_le_iff_le_add,add_comm]
    simpa [Walk.edges_append] using walkBound hw (p.append q)
  let L := fun (i : (Fin n × Fin n) ⊕ (Fin n × Fin n × Fin n))
      (d : Fin n → Fin n → ℝ) =>
    Sum.elim (fun p => d p.1 p.2 - d p.2 p.1)
      (fun p => d p.1 p.2.1 + d p.2.1 p.2.2 - d p.1 p.2.2) i
  let P := fun d : Fin n → Fin n → ℝ =>
    ∃ f : Fin n → lp (fun _ : ℕ => ℝ) 1, ∀ u v,
      d u v ≤ ‖f u - f v‖ ∧ ‖f u - f v‖ ≤ c * d u v
  suffices P D by
    obtain ⟨f,h⟩ := this
    exact ⟨f,1,one_pos,by simpa [D] using h⟩
  refine splitCone L ?_ ?_ P ?_ D ?_ (embed n G minor conn w hw)
  · intro i x y a
    cases i <;> simp [L] <;> ring
  · intro i y
    cases i <;> simp [L] <;> ring
  · intro a b ha hb x y hx hy
    obtain ⟨f,hf⟩ := hx
    obtain ⟨g,hg⟩ := hy
    obtain ⟨J,hJ⟩ := join a b ha hb
    refine ⟨fun u => J (f u) (g u),?_⟩
    intro u v
    simp only [hJ,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    constructor
    · exact add_le_add (mul_le_mul_of_nonneg_left (hf u v).1 ha)
        (mul_le_mul_of_nonneg_left (hg u v).1 hb)
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (hf u v).2 ha)
      (mul_le_mul_of_nonneg_left (hg u v).2 hb))
    exact le_of_eq (by ring)
  · rintro (⟨u,v⟩|⟨u,v,z⟩)
    · exact sub_nonneg.mpr (rev v u)
    exact sub_nonneg.mpr (tri u v z)

end OMA.R_wp_gnrs_conjecture_R2