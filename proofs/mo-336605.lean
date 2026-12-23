import OMAStatements.S_mo_336605

/-!
# The universal cover of Sz(8) answers both questions negatively
Source: https://mathoverflow.net/questions/336605/are-all-exceptional-schur-covers-sub-sporadic
Credit: @Cameron-Lyons

This proof uses only the ordinary table inputs specified in the statement.
In particular it does not require the classification of maximal subgroups
of the Monster. The degree 28 row of the source is the sum of two conjugate
characters. Its zeros remove most of the class-fusion ambiguity.

For a proposed embedding, multiply this row by the restriction of a target
character. The average has to be a nonnegative integer. We group the
contributions over the three central involutions, evaluating three times
the sum so that each term on an odd-order lift can be distributed evenly.
This excludes Ru, Co1, B and 2.B. All calculations are in the kernel.

The remaining Monster case uses the centralizer K of a 13B element.
Its normal Sylow 13-subgroup P has index 24. An involution centralizer
in K has index 169. Coprimality implies that P already acts transitively
on the single class of involutions. Two commuting involutions would have
the same image modulo P, forcing equality since P has odd order.
-/

namespace OMA.S_mo_336605

open Function Finset Subgroup Representation
open scoped Classical BigOperators

noncomputable section

/-! ## The integral character obstruction -/

section

variable {H G : Type} [Group H] [Group G]

lemma Ordinary.integer_mean [Fintype H] {θ : H → ℤ} {χ : G → ℤ}
    (ht : Ordinary θ) (hc : Ordinary χ) (f : H →* G) :
    ∃ k : ℕ, ∑ g : H, θ g * χ (f g) = (Nat.card H : ℤ) * k := by
  obtain ⟨m,ρ,hρ⟩ := ht
  obtain ⟨n,σ,hσ⟩ := hc
  let τ : Representation ℂ H (Fin n → ℂ) := MonoidHom.comp σ f
  have htau (g : H) : τ.character g = (χ (f g) : ℂ) := hσ (f g)
  let : Invertible (Nat.card H : ℂ) := invertibleOfNonzero (by
    exact_mod_cast Nat.card_pos (α := H) |>.ne')
  let k := Module.finrank ℂ (invariants (tprod ρ τ))
  have h := (tprod ρ τ).card_inv_mul_sum_char_eq_finrank
  apply_fun ((Nat.card H : ℂ) * ·) at h
  rw [mul_inv_cancel_left₀ (by exact_mod_cast Nat.card_pos (α := H) |>.ne'), char_tensor] at h
  simp only [Pi.mul_apply,hρ,htau] at h
  refine ⟨k,?_⟩
  exact_mod_cast h

lemma Ordinary.conj {χ : G → ℤ} (hc : Ordinary χ) (f : H →* G) {x y : H}
    (h : IsConj x y) : χ (f x) = χ (f y) := by
  obtain ⟨_,ρ,hρ⟩ := hc
  obtain ⟨z,rfl⟩ := isConj_iff.mp h
  rw [map_mul,map_mul,map_inv]
  have he := ρ.char_conj (f x) (f z)
  rw [hρ,hρ] at he
  exact_mod_cast he.symm

end

/-! ## Sum over the three central involutions -/

section

variable {H G : Type} [Group H] [Group G]

variable [Fintype H]

omit [Group H] in
lemma weighted_mark (s : Finset H) (f : H → ℤ) :
    ∑ x : H, mark s x * f x = ∑ x ∈ s, f x := by
  simp [mark, ite_mul]

lemma weighted_translate (s : Finset H) (f : H → ℤ) (z : H) :
    ∑ x : H, mark s (z⁻¹ * x) * f x = ∑ x ∈ s, f (z*x) := by
  rw [← weighted_mark s (fun x => f (z*x))]
  exact Fintype.sum_equiv (Equiv.mulLeft z⁻¹) _ _ (fun x => by simp)

def batch (s : Finset H) (f : H → ℤ) (z : H) : ℤ := ∑ x ∈ s, (f x + 3 * f (z*x))

lemma weighted_lifts (Z s : Finset H) (hz : Z.card = 3) (f : H → ℤ) :
    3 * ∑ x : H, lifts Z s x * f x = ∑ z ∈ Z, batch s f z := by
  simp only [lifts, add_mul, Finset.sum_mul, Finset.sum_add_distrib, weighted_mark]
  rw [sum_comm (s := univ) (t := Z)]
  simp only [weighted_translate, batch, sum_add_distrib, ← Finset.mul_sum,
    sum_const, hz, nsmul_eq_mul, Nat.cast_ofNat]
  ring

def subtotal (V W : Finset H) (f : H → ℤ) (z : H) : ℤ :=
  84 * f z - 2 * batch V f z + 2 * batch W f z

lemma expand (Z J V W : Finset H) (hz : Z.card = 3) (f : H → ℤ) :
    3 * ∑ x : H, row28 Z J V W x * f x =
      84 * f 1 - 12 * (∑ x ∈ J, f x) + ∑ z ∈ Z, subtotal V W f z := by
  simp only [row28, add_mul,sub_mul,mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum,weighted_mark,sum_singleton,subtotal]
  linear_combination -2 * weighted_lifts Z V hz f + 2 * weighted_lifts Z W hz f

end

/-! ## Contributions from the power-map columns -/

section

variable {H G : Type} [Group H] [Group G]

lemma commutes {z : H} (hz : z ∈ center H) (f : H →* G) (v : H) :
    Commute (f z) (f v) :=
  (show Commute z v from (mem_center_iff.mp hz v).symm).map f

lemma reflects (f : H →* G) (hf : Injective f) {z : H} (h : f z ∈ center G) :
    z ∈ center H := by
  apply mem_center_iff.mpr
  intro g
  apply hf
  simpa only [map_mul] using mem_center_iff.mp h (f g)

lemma column_total {χ : G → ℤ} (f : H →* G) (hf : Injective f)
    {V W : Finset H} (hv : V.card = 5824) (hw : W.card = 6720)
    (h5 : ∀ v ∈ V, orderOf v = 5) (h13 : ∀ w ∈ W, orderOf w = 13)
    {z : H} (hz : z ∈ center H) {a b c : ℤ} (r : Column χ (f z) a b c) :
    subtotal V W (χ ∘ f) z = 84 * a - 11648 * b + 13440 * c := by
  have hV : batch V (χ ∘ f) z = 5824 * b := by
    unfold batch
    trans ∑ _ ∈ V, b
    · apply sum_congr rfl
      intro v h
      simp only [comp_apply, map_mul]
      exact r.2.1 (f v) ((orderOf_injective f hf v).trans (h5 v h)) (commutes hz f v)
    · simp [hv]
  have hW : batch W (χ ∘ f) z = 6720 * c := by
    unfold batch
    trans ∑ _ ∈ W, c
    · apply sum_congr rfl
      intro w h
      simp only [comp_apply, map_mul]
      exact r.2.2 (f w) ((orderOf_injective f hf w).trans (h13 w h)) (commutes hz f w)
    · simp [hw]
  rw [subtotal,hV,hW,comp_apply,r.1]
  ring

def Totals (F : Family) (k : ℤ) : Prop :=
  match F with
  | .ru => k = 54936
  | .co => k = -138768
  | .baby => k = -449988 ∨ k = -144228

end

/-! ## The possible contributions, including the central kernel in 2.B -/

section

variable {H G : Type} [Group H] [Group G]

lemma entries_totals {F : Family} {χ : G → ℤ} (f : H →* G) (hf : Injective f)
    {Z V W : Finset H} (hz : Z.card = 3) (hv : V.card = 5824) (hw : W.card = 6720)
    (hc : ∀ z ∈ Z, z ∈ center H ∧ orderOf z = 2)
    (h5 : ∀ v ∈ V, orderOf v = 5) (h13 : ∀ w ∈ W, orderOf w = 13)
    (hu : ∀ u v : G, u ∈ center G → v ∈ center G → orderOf u = 2 → orderOf v = 2 → u = v)
    (h3 : F = .baby → ∀ w : G, orderOf w = 13 → χ w = 3)
    (he : ∀ z ∈ Z, Entries F χ (f z)) :
    ∀ z ∈ Z, Totals F (subtotal V W (χ ∘ f) z) := by
  intro z h
  have calcRow := fun {a b c : ℤ} (r : Column χ (f z) a b c) =>
    column_total f hf hv hw h5 h13 (hc z h).1 r
  cases F with
  | ru => exact calcRow (he z h)
  | co => exact calcRow (he z h)
  | baby =>
    rcases he z h with ⟨hcz,hm,htr⟩ | ⟨_,r|r⟩
    · obtain ⟨u,huZ,hn⟩ : ∃ u ∈ Z, f u ∉ center G := by
        by_contra! hall
        have h1 : Z.card ≤ 1 := card_le_one.mpr fun a ha b hb =>
          hf (hu _ _ (hall a ha) (hall b hb)
            ((orderOf_injective f hf a).trans (hc a ha).2)
            ((orderOf_injective f hf b).trans (hc b hb).2))
        omega
      have hval := ((show f u ∈ center G ∧ χ (f u) = 4371 ∧
          (∀ x, χ (f u * x) = χ x) ∨ _ from he u huZ).resolve_left
            (fun h0 => hn h0.1)).1
      left
      have bv : batch V (χ ∘ f) z = 5824 * 84 := by
        unfold batch
        trans ∑ _ ∈ V, (84 : ℤ)
        · apply sum_congr rfl
          intro v hv'
          simp only [comp_apply,map_mul,htr]
          rw [hval _ ((orderOf_injective f hf v).trans (h5 v hv')) (commutes (hc u huZ).1 f v)]
          norm_num
        · simp [hv]
      have bw : batch W (χ ∘ f) z = 6720 * 12 := by
        unfold batch
        trans ∑ _ ∈ W, (12 : ℤ)
        · apply sum_congr rfl
          intro w hw'
          simp only [comp_apply,map_mul,htr]
          rw [h3 rfl _ ((orderOf_injective f hf w).trans (h13 w hw'))]
          norm_num
        · simp [hw]
      rw [subtotal,bv,bw,comp_apply,hm]
      norm_num
    · exact Or.inl (calcRow r)
    · exact Or.inr (calcRow r)

end

/-! ## The incompatible multiplicities -/

section

variable {H G : Type} [Group H] [Group G]

lemma mismatch (F : Family) (s a b c : ℤ) (k : ℕ)
    (hs : SquareEntry F s) (ha : Totals F a) (hb : Totals F b) (hc : Totals F c) :
    3 * (116480 * (k : ℤ)) ≠ 84 * degree F - 12 * (1820 * s) + (a + (b + c)) := by
  cases F <;> simp only [Totals, SquareEntry, degree] at * <;> omega

lemma trace_exclusion [Finite H] (hH : SuzukiCoverData H)
    (F : Family) (hG : TraceData F G) (f : H →* G) (hf : Injective f) : False := by
  let _ := Fintype.ofFinite H
  obtain ⟨nH,_,Z,J,V,W,hz,hj,hv,hw,hc,hi,hconj,h5,h13,hθ⟩ := hH
  obtain ⟨hu,χ,hχ,h1,hq,he,h3⟩ := hG
  obtain ⟨w,hW⟩ := card_pos.mp (show 0 < W.card by omega)
  have cols := entries_totals f hf hz hv hw hc h5 h13 hu h3
    (fun z h => he _ (f w) ((orderOf_injective f hf _).trans (hc z h).2)
      ((orderOf_injective f hf _).trans (h13 w hW)) (commutes (hc z h).1 f w))
  obtain ⟨j,hJ⟩ := card_pos.mp (show 0 < J.card by omega)
  obtain ⟨hn,y,hy,e⟩ := hi j hJ
  have hs : SquareEntry F (χ (f j)) := by
    have hpow : f y ^ 2 = f j := by rw [←map_pow,e]
    rw [←hpow]
    exact hq _ ((orderOf_injective f hf _).trans hy) (by
      rw [hpow]
      exact fun h => hn (reflects f hf h))
  have hsum : ∑ x ∈ J, (χ ∘ f) x = 1820 * χ (f j) := by
    trans ∑ _ ∈ J, χ (f j)
    · exact sum_congr rfl fun x h => hχ.conj f (hconj x h j hJ)
    · simp [hj]
  obtain ⟨k,hk⟩ := hθ.integer_mean hχ f
  have hm := (congrArg ((3 : ℤ) * ·) hk).symm.trans (expand Z J V W hz (χ ∘ f))
  rw [nH,hsum,comp_apply,map_one,h1] at hm
  obtain ⟨a,b,c,hab,hac,hbc,rfl⟩ := card_eq_three.mp hz
  rw [sum_insert (by simp [hab,hac]), sum_insert (by simp [hbc]), sum_singleton] at hm
  exact mismatch _ _ _ _ _ k hs (cols a (by simp)) (cols b (by simp))
    (cols c (by simp)) hm

end

/-! ## The normal subgroup of order 2197 -/

section

variable {H G : Type} [Group H] [Group G]

/-- The 13B centralizer has a unique Sylow 13-subgroup. -/
lemma normal_prime [Finite G] (h : Nat.card G = 52728) :
    ∃ P : Subgroup G, P.Normal ∧ Nat.card P = 2197 ∧ P.index = 24 := by
  let _ : Fact (Nat.Prime 13) := ⟨by decide⟩
  let P : Sylow 13 G := Classical.arbitrary _
  have hn : Nat.card (P : Subgroup G) = 2197 := by
    rw [P.card_eq_multiplicity,h]
    have hp : Nat.Prime 13 := by decide
    have H (k : ℕ) : 13 ^ k ∣ 52728 ↔ k ≤ (Nat.factorization 52728) 13 :=
      hp.pow_dvd_iff_le_factorization (by decide)
    have h3 := (H 3).mp (by decide)
    have h4 := mt (H 4).mpr (by decide)
    rw [show (Nat.factorization 52728) 13 = 3 by omega]
    decide
  have hi : (P : Subgroup G).index = 24 := by
    have H := (P : Subgroup G).card_mul_index
    rw [h,hn] at H
    omega
  have hd := P.card_dvd_index
  rw [hi] at hd
  have hm := card_sylow_modEq_one 13 G
  have he : Nat.card (Sylow 13 G) = 1 := by
    have hle := Nat.le_of_dvd (by decide : 0 < 24) hd
    change Nat.card (Sylow 13 G) % 13 = 1 % 13 at hm
    have hor : Nat.card (Sylow 13 G) = 1 ∨ Nat.card (Sylow 13 G) = 14 := by omega
    exact hor.resolve_right (by intro h14; rw [h14] at hd; norm_num at hd)
  let _ := (Nat.card_eq_one_iff_unique.mp he).1
  exact ⟨_,P.normal_of_subsingleton,hn,hi⟩

end

/-! ## The 13B centralizer has no Klein four subgroup -/

section

variable {H G : Type} [Group H] [Group G]

/-- The centralizer index is coprime to the Sylow index. Thus all involutions
have the same image modulo the odd-order normal subgroup. -/
lemma commuting_equal [Finite G] (h : Local13 G) {u v : G}
    (hu : orderOf u = 2) (hv : orderOf v = 2) (hc : Commute u v) : u = v := by
  obtain ⟨P,hP,nP,iP⟩ := normal_prime h.1
  obtain ⟨hcj,nC⟩ := h.2 u v hu hv
  let C := centralizer ({u} : Set G)
  have iC : C.index = 169 := by
    have e := C.card_mul_index
    change Nat.card C = 312 at nC
    rw [nC,h.1] at e
    omega
  have join : P ⊔ C = ⊤ := by
    apply index_eq_one.mp
    have d₁ := index_dvd_of_le (show P ≤ P ⊔ C from le_sup_left)
    have d₂ := index_dvd_of_le (show C ≤ P ⊔ C from le_sup_right)
    rw [iP] at d₁
    rw [iC] at d₂
    have hd := Nat.dvd_gcd d₁ d₂
    rw [show Nat.gcd 24 169 = 1 by decide] at hd
    exact Nat.dvd_one.mp hd
  obtain ⟨g,hg⟩ := isConj_iff.mp hcj
  obtain ⟨p,hp,c,hc',rfl⟩ := mem_sup_of_normal_left.mp
    (show g ∈ P ⊔ C by rw [join]; exact mem_top _)
  let π := QuotientGroup.mk' P
  have hπ : π p = 1 := (QuotientGroup.eq_one_iff p).mpr hp
  have he : π u = π v := by
    rw [←hg,map_mul,map_mul,map_inv,map_mul,hπ,one_mul,
      ←map_mul,mem_centralizer_singleton_iff.mp hc',map_mul,mul_inv_cancel_right]
  have hd := P.orderOf_dvd_natCard (show u⁻¹*v ∈ P from QuotientGroup.eq.mp he)
  rw [nP] at hd
  have h2 : orderOf (u⁻¹*v) ∣ 2 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [hc.inv_left.mul_pow, inv_pow, ← hu, pow_orderOf_eq_one, hu, ← hv, pow_orderOf_eq_one,
      inv_one,one_mul]
  apply inv_mul_eq_one.mp
  apply orderOf_eq_one_iff.mp
  exact Nat.dvd_one.mp (by simpa using Nat.dvd_gcd h2 hd)

end

/-! ## Centralizer tests for the remaining targets -/

section

variable {H G : Type} [Group H] [Group G]

lemma restrict_center (f : H →* G) (hf : Injective f) {z : H} (hz : z ∈ center H) :
    ∃ g : H →* Cent (f z), Injective g := by
  let g := f.codRestrict (centralizer {f z}) (fun x =>
    mem_centralizer_singleton_iff.mpr (commutes hz f x).symm.eq)
  exact ⟨g,fun _ _ h => hf (congrArg Subtype.val h)⟩

lemma large_cent [Finite G] (nc : Nat.card (center H) = 4) (f : H →* G)
    (hf : Injective f) {w : H} (hw : orderOf w = 13) :
    52 ∣ Nat.card (Cent (f w)) := by
  let C := centralizer ({f w} : Set G)
  let g : center H →* C := (f.comp (center H).subtype).codRestrict C fun x =>
    mem_centralizer_singleton_iff.mpr (commutes x.property f w).eq
  have h4 := card_dvd_of_injective g (fun _ _ h =>
    Subtype.ext (hf (congrArg Subtype.val h)))
  rw [nc] at h4
  let x : C := ⟨f w,mem_centralizer_singleton_iff.mpr rfl⟩
  have he : orderOf x = 13 := ((Subgroup.orderOf_coe x).symm.trans
    (orderOf_injective f hf w)).trans hw
  have h13 := _root_.orderOf_dvd_natCard x
  rw [he] at h13
  exact (show Nat.Coprime 4 13 by decide).mul_dvd_of_dvd_of_dvd h4 h13

lemma small_cent {n : ℕ} (h : n ∈ ([13,39,78,234,702] : List ℕ)) : ¬ 52 ∣ n := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  omega

end

/-! ## Combine the cases -/

section

variable {H G : Type} [Group H] [Group G]

theorem obstruction [Finite H] [Finite G] (src : SuzukiCoverData H) (tgt : SporadicData G)
    (f : H →* G) (hf : Injective f) : False := by
  have hh := src
  obtain ⟨nH,nZ,Z,J,V,W,hz,_,_,hw,hc,_,_,_,h13,_⟩ := hh
  obtain ⟨w,hW⟩ := card_pos.mp (show 0 < W.card by omega)
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp (show 1 < Z.card by omega)
  have ow := (orderOf_injective f hf w).trans (h13 w hW)
  have oa := (orderOf_injective f hf a).trans (hc a ha).2
  have ob := (orderOf_injective f hf b).trans (hc b hb).2
  have ca := commutes (hc a ha).1 f w
  have cb := commutes (hc b hb).1 f w
  rcases tgt with h | h | h | ⟨F,h⟩ | h
  · apply h
    rw [←nH]
    exact card_dvd_of_injective f hf
  · exact small_cent (h (f w) ow) (large_cent nZ f hf (h13 w hW))
  · exact hab (hf (h _ _ _ ow oa ob ca cb))
  · exact trace_exclusion src F h f hf
  rcases h _ ow with hA | hB
  · obtain ⟨g,hg⟩ := restrict_center f hf (hc a ha).1
    exact trace_exclusion src .baby (hA (f a) oa ca) g hg
  · let u : Cent (f w) := ⟨f a,mem_centralizer_singleton_iff.mpr ca.eq⟩
    let v : Cent (f w) := ⟨f b,mem_centralizer_singleton_iff.mpr cb.eq⟩
    have hu : orderOf u = 2 := (Subgroup.orderOf_coe u).symm.trans oa
    have hv : orderOf v = 2 := (Subgroup.orderOf_coe v).symm.trans ob
    have huv : Commute u v := Subtype.ext (commutes (hc a ha).1 f b).eq
    exact hab (hf (congrArg Subtype.val (commuting_equal hB hu hv huv)))

end

end

end OMA.S_mo_336605

open OMA.S_mo_336605

theorem OMA.solution : type_of% @OMA.S_mo_336605.main := by
  intro S T gs gt fs ft hs ht f hf
  exact obstruction hs ht f hf
