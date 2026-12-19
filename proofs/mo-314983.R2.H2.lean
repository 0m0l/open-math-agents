import OMAReductions.R_mo_314983_R2

/-!
Proof of `OMA.R_mo_314983_R2.H2`: an integral vertex placement in general position
passes the rational determinant crossing test if and only if it yields a 1-plane
straight-line drawing.

Under general position (`gen B`), distinct vertices have distinct first coordinates
(so `pos ∘ B` is injective) and no three vertices are collinear (so no vertex lies
on the open segment between two others, and two edges sharing an endpoint cannot
meet in their open interiors). For two vertex-disjoint edges `(i, j)` and `(k, l)`,
Cramer's rule equates `(1 - s) p_i + s p_j = (1 - t) p_k + t p_l` with
`s * z = ori (B i) (B k) (B l)` and `t * z = ori (B i) (B k) (B j)`, with `z ≠ 0`
forced by non-collinearity of `(i, k, l)`, identifying open-segment intersection
with `meet B i j k l`.
-/

namespace OMA.P_mo_314983_R2_H2

open OMA.S_mo_314983

private def pos (a : Fin 2 → ℤ) : Plane :=
  WithLp.toLp 2 fun c => ((a c : ℚ) : ℝ)

private def ori (a b c : Fin 2 → ℤ) : ℚ :=
  ((b 0 : ℚ) - a 0) * ((c 1 : ℚ) - a 1) - ((b 1 : ℚ) - a 1) * ((c 0 : ℚ) - a 0)

private def gen {n : ℕ} (a : Fin n → Fin 2 → ℤ) : Prop :=
  (∀ i j, i ≠ j → (a i 0 : ℚ) ≠ a j 0) ∧
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ori (a i) (a j) (a k) ≠ 0

private def inside (x z : ℚ) : Prop :=
  (0 < x ∧ x < z) ∨ (z < x ∧ x < 0)

private def meet {n : ℕ} (a : Fin n → Fin 2 → ℤ) (i j k l : Fin n) : Prop :=
  let z := ((a j 0 : ℚ) - a i 0) * ((a l 1 : ℚ) - a k 1) -
    ((a j 1 : ℚ) - a i 1) * ((a l 0 : ℚ) - a k 0)
  i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l ∧ inside (ori (a i) (a k) (a l)) z ∧ inside (ori (a i) (a k) (a j)) z

private lemma pos_apply (a : Fin 2 → ℤ) (c : Fin 2) :
    pos a c = ((a c : ℚ) : ℝ) := rfl

private lemma injective_pos_comp {n : ℕ} {B : Fin n → Fin 2 → ℤ} (hgen : gen B) :
    Function.Injective (pos ∘ B) := by
  intro i j hij
  by_contra hne
  have h0 : pos (B i) 0 = pos (B j) 0 := congrArg (fun v : Plane => v 0) hij
  simp only [pos_apply] at h0
  exact hgen.1 i j hne (Rat.cast_injective h0)

private lemma disjoint_openSegment_range {n : ℕ} {B : Fin n → Fin 2 → ℤ} (hgen : gen B)
    {i j : Fin n} (hij : i ≠ j) :
    Disjoint (openSegment ℝ (pos (B i)) (pos (B j))) (Set.range (pos ∘ B)) := by
  rw [Set.disjoint_left]
  rintro p hp ⟨k, rfl⟩
  rw [openSegment_eq_image] at hp
  rcases hp with ⟨s, ⟨hs0, hs1⟩, hq⟩
  have hx : (1 - s) * ((B i 0 : ℚ) : ℝ) + s * ((B j 0 : ℚ) : ℝ) = ((B k 0 : ℚ) : ℝ) := by
    have := congrArg (fun v : Plane => v 0) hq
    simpa [pos_apply] using this
  have hy : (1 - s) * ((B i 1 : ℚ) : ℝ) + s * ((B j 1 : ℚ) : ℝ) = ((B k 1 : ℚ) : ℝ) := by
    have := congrArg (fun v : Plane => v 1) hq
    simpa [pos_apply] using this
  by_cases hki : k = i
  · subst hki
    have hdiff : s * (((B j 0 : ℚ) : ℝ) - ((B k 0 : ℚ) : ℝ)) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with hs | h0
    · linarith
    · have : (B k 0 : ℚ) = (B j 0 : ℚ) :=
        Rat.cast_injective (show ((B k 0 : ℚ) : ℝ) = ((B j 0 : ℚ) : ℝ) by linarith)
      exact hgen.1 k j hij this
  · by_cases hkj : k = j
    · subst hkj
      have hdiff : (1 - s) * (((B i 0 : ℚ) : ℝ) - ((B k 0 : ℚ) : ℝ)) = 0 := by linarith
      rcases mul_eq_zero.mp hdiff with hs | h0
      · linarith
      · have : (B i 0 : ℚ) = (B k 0 : ℚ) :=
          Rat.cast_injective (show ((B i 0 : ℚ) : ℝ) = ((B k 0 : ℚ) : ℝ) by linarith)
        exact hgen.1 i k hij this
    · have hori_real :
          (((ori (B i) (B j) (B k) : ℚ) : ℝ)) = 0 := by
        simp only [ori, Rat.cast_sub, Rat.cast_mul]
        linear_combination
          (((B j 0 : ℚ) : ℝ) - ((B i 0 : ℚ) : ℝ)) * (-hy) +
          (((B j 1 : ℚ) : ℝ) - ((B i 1 : ℚ) : ℝ)) * hx
      have hori : ori (B i) (B j) (B k) = 0 := Rat.cast_eq_zero.mp hori_real
      exact hgen.2 i j k hij (Ne.symm hki) (Ne.symm hkj) hori

private lemma openSegment_disjoint_of_shared_left {n : ℕ} {B : Fin n → Fin 2 → ℤ} (hgen : gen B)
    {i j l : Fin n} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ¬ (openSegment ℝ (pos (B i)) (pos (B j)) ∩ openSegment ℝ (pos (B i)) (pos (B l))).Nonempty := by
  rintro ⟨p, hp1, hp2⟩
  rw [openSegment_eq_image] at hp1 hp2
  rcases hp1 with ⟨s, ⟨hs0, _⟩, rfl⟩
  rcases hp2 with ⟨t, ⟨_ht0, _⟩, hq⟩
  have hx : (1 - t) * ((B i 0 : ℚ) : ℝ) + t * ((B l 0 : ℚ) : ℝ) =
      (1 - s) * ((B i 0 : ℚ) : ℝ) + s * ((B j 0 : ℚ) : ℝ) := by
    have := congrArg (fun v : Plane => v 0) hq
    simpa [pos_apply] using this
  have hy : (1 - t) * ((B i 1 : ℚ) : ℝ) + t * ((B l 1 : ℚ) : ℝ) =
      (1 - s) * ((B i 1 : ℚ) : ℝ) + s * ((B j 1 : ℚ) : ℝ) := by
    have := congrArg (fun v : Plane => v 1) hq
    simpa [pos_apply] using this
  have hmul : s * ((ori (B i) (B j) (B l) : ℚ) : ℝ) = 0 := by
    simp only [ori, Rat.cast_sub, Rat.cast_mul]
    linear_combination
      (((B l 1 : ℚ) : ℝ) - ((B i 1 : ℚ) : ℝ)) * (-hx) +
      (((B l 0 : ℚ) : ℝ) - ((B i 0 : ℚ) : ℝ)) * hy
  rcases mul_eq_zero.mp hmul with hs | hori
  · linarith
  · exact hgen.2 i j l hij hil hjl (Rat.cast_eq_zero.mp hori)

private lemma meet_iff_openSegment_nonempty {n : ℕ} {B : Fin n → Fin 2 → ℤ} (hgen : gen B)
    {i j k l : Fin n} (hij : i ≠ j) (hkl : k ≠ l) (hne : s(i, j) ≠ s(k, l)) :
    meet B i j k l ↔
      (openSegment ℝ (pos (B i)) (pos (B j)) ∩ openSegment ℝ (pos (B k)) (pos (B l))).Nonempty := by
  let z : ℚ := ((B j 0 : ℚ) - B i 0) * ((B l 1 : ℚ) - B k 1) -
    ((B j 1 : ℚ) - B i 1) * ((B l 0 : ℚ) - B k 0)
  let ns : ℚ := ori (B i) (B k) (B l)
  let nt : ℚ := ori (B i) (B k) (B j)
  constructor
  · rintro ⟨_, _, _, _, hins_s, hins_t⟩
    have hz_ne : (z : ℝ) ≠ 0 := by
      intro hz0
      have hzq : z = 0 := Rat.cast_eq_zero.mp hz0
      rcases hins_s with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
    let s : ℝ := (ns : ℝ) / (z : ℝ)
    let t : ℝ := (nt : ℝ) / (z : ℝ)
    have hs_bounds : 0 < s ∧ s < 1 := by
      rcases hins_s with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1' : (0 : ℝ) < (ns : ℝ) := by simpa using (Rat.cast_lt (K := ℝ)).mpr h1
        have h2' : (ns : ℝ) < (z : ℝ) := (Rat.cast_lt (K := ℝ)).mpr h2
        have hzpos : (0 : ℝ) < (z : ℝ) := lt_trans h1' h2'
        exact ⟨div_pos h1' hzpos, (div_lt_one hzpos).mpr h2'⟩
      · have h1' : (z : ℝ) < (ns : ℝ) := (Rat.cast_lt (K := ℝ)).mpr h1
        have h2' : (ns : ℝ) < 0 := by simpa using (Rat.cast_lt (K := ℝ)).mpr h2
        have hzneg : (z : ℝ) < 0 := lt_trans h1' h2'
        refine ⟨div_pos_of_neg_of_neg h2' hzneg, ?_⟩
        rw [div_lt_iff_of_neg hzneg]
        linarith
    have ht_bounds : 0 < t ∧ t < 1 := by
      rcases hins_t with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have h1' : (0 : ℝ) < (nt : ℝ) := by simpa using (Rat.cast_lt (K := ℝ)).mpr h1
        have h2' : (nt : ℝ) < (z : ℝ) := (Rat.cast_lt (K := ℝ)).mpr h2
        have hzpos : (0 : ℝ) < (z : ℝ) := lt_trans h1' h2'
        exact ⟨div_pos h1' hzpos, (div_lt_one hzpos).mpr h2'⟩
      · have h1' : (z : ℝ) < (nt : ℝ) := (Rat.cast_lt (K := ℝ)).mpr h1
        have h2' : (nt : ℝ) < 0 := by simpa using (Rat.cast_lt (K := ℝ)).mpr h2
        have hzneg : (z : ℝ) < 0 := lt_trans h1' h2'
        refine ⟨div_pos_of_neg_of_neg h2' hzneg, ?_⟩
        rw [div_lt_iff_of_neg hzneg]
        linarith
    refine ⟨(1 - s) • pos (B i) + s • pos (B j), ?_, ?_⟩
    · rw [openSegment_eq_image]
      exact ⟨s, hs_bounds, rfl⟩
    · rw [openSegment_eq_image]
      refine ⟨t, ht_bounds, ?_⟩
      ext c
      fin_cases c
      · change (1 - t) * ((B k 0 : ℚ) : ℝ) + t * ((B l 0 : ℚ) : ℝ) =
            (1 - s) * ((B i 0 : ℚ) : ℝ) + s * ((B j 0 : ℚ) : ℝ)
        dsimp only [s, t]
        field_simp [hz_ne]
        simp only [z, ns, nt, ori, Rat.cast_sub, Rat.cast_mul]
        ring
      · change (1 - t) * ((B k 1 : ℚ) : ℝ) + t * ((B l 1 : ℚ) : ℝ) =
            (1 - s) * ((B i 1 : ℚ) : ℝ) + s * ((B j 1 : ℚ) : ℝ)
        dsimp only [s, t]
        field_simp [hz_ne]
        simp only [z, ns, nt, ori, Rat.cast_sub, Rat.cast_mul]
        ring
  · intro hne_inter
    have hik : i ≠ k := by
      intro h; subst h
      have hjl : j ≠ l := fun hjl => by subst hjl; exact hne rfl
      exact openSegment_disjoint_of_shared_left hgen hij hkl hjl hne_inter
    have hil : i ≠ l := by
      intro h; subst h
      have hjk : j ≠ k := fun hjk => by subst hjk; exact hne (Sym2.eq_swap)
      rw [openSegment_symm ℝ (pos (B k)) (pos (B i))] at hne_inter
      exact openSegment_disjoint_of_shared_left hgen hij (Ne.symm hkl) hjk hne_inter
    have hjk : j ≠ k := by
      intro h; subst h
      have hil' : i ≠ l := fun hil' => by subst hil'; exact hne (Sym2.eq_swap)
      rw [openSegment_symm ℝ (pos (B i)) (pos (B j))] at hne_inter
      exact openSegment_disjoint_of_shared_left hgen (Ne.symm hij) hkl hil' hne_inter
    have hjl : j ≠ l := by
      intro h; subst h
      rw [openSegment_symm ℝ (pos (B i)) (pos (B j)),
        openSegment_symm ℝ (pos (B k)) (pos (B j))] at hne_inter
      exact openSegment_disjoint_of_shared_left hgen (Ne.symm hij) (Ne.symm hkl) hik hne_inter
    rcases hne_inter with ⟨p, hp1, hp2⟩
    rw [openSegment_eq_image] at hp1 hp2
    rcases hp1 with ⟨s, ⟨hs0, hs1⟩, rfl⟩
    rcases hp2 with ⟨t, ⟨ht0, ht1⟩, hq⟩
    have hx : (1 - t) * ((B k 0 : ℚ) : ℝ) + t * ((B l 0 : ℚ) : ℝ) =
        (1 - s) * ((B i 0 : ℚ) : ℝ) + s * ((B j 0 : ℚ) : ℝ) := by
      have := congrArg (fun v : Plane => v 0) hq
      simpa [pos_apply] using this
    have hy : (1 - t) * ((B k 1 : ℚ) : ℝ) + t * ((B l 1 : ℚ) : ℝ) =
        (1 - s) * ((B i 1 : ℚ) : ℝ) + s * ((B j 1 : ℚ) : ℝ) := by
      have := congrArg (fun v : Plane => v 1) hq
      simpa [pos_apply] using this
    have hsz : s * (z : ℝ) = (ns : ℝ) := by
      simp only [z, ns, ori, Rat.cast_sub, Rat.cast_mul]
      linear_combination
        (((B l 1 : ℚ) : ℝ) - ((B k 1 : ℚ) : ℝ)) * (-hx) +
        (((B l 0 : ℚ) : ℝ) - ((B k 0 : ℚ) : ℝ)) * hy
    have htz : t * (z : ℝ) = (nt : ℝ) := by
      simp only [z, nt, ori, Rat.cast_sub, Rat.cast_mul]
      linear_combination
        (((B j 1 : ℚ) : ℝ) - ((B i 1 : ℚ) : ℝ)) * (-hx) +
        (((B j 0 : ℚ) : ℝ) - ((B i 0 : ℚ) : ℝ)) * hy
    have hns_ne : ns ≠ 0 := hgen.2 i k l hik hil hkl
    have hz_ne : z ≠ 0 := by
      intro hz0
      have hns0 : (ns : ℝ) = 0 := by
        rw [← hsz, hz0]
        simp
      exact hns_ne (Rat.cast_eq_zero.mp hns0)
    refine ⟨hik, hil, hjk, hjl, ?_, ?_⟩
    · rcases lt_or_gt_of_ne hz_ne with hzneg | hzpos
      · right
        have hzneg' : (z : ℝ) < 0 := by simpa using (Rat.cast_lt (K := ℝ)).mpr hzneg
        have h1 : (z : ℝ) < (ns : ℝ) := by nlinarith
        have h2 : (ns : ℝ) < 0 := by nlinarith
        exact ⟨(Rat.cast_lt (K := ℝ)).mp h1, (Rat.cast_lt (K := ℝ)).mp (by simpa using h2)⟩
      · left
        have hzpos' : (0 : ℝ) < (z : ℝ) := by simpa using (Rat.cast_lt (K := ℝ)).mpr hzpos
        have h1 : (0 : ℝ) < (ns : ℝ) := by nlinarith
        have h2 : (ns : ℝ) < (z : ℝ) := by nlinarith
        exact ⟨(Rat.cast_lt (K := ℝ)).mp (by simpa using h1), (Rat.cast_lt (K := ℝ)).mp h2⟩
    · rcases lt_or_gt_of_ne hz_ne with hzneg | hzpos
      · right
        have hzneg' : (z : ℝ) < 0 := by simpa using (Rat.cast_lt (K := ℝ)).mpr hzneg
        have h1 : (z : ℝ) < (nt : ℝ) := by nlinarith
        have h2 : (nt : ℝ) < 0 := by nlinarith
        exact ⟨(Rat.cast_lt (K := ℝ)).mp h1, (Rat.cast_lt (K := ℝ)).mp (by simpa using h2)⟩
      · left
        have hzpos' : (0 : ℝ) < (z : ℝ) := by simpa using (Rat.cast_lt (K := ℝ)).mpr hzpos
        have h1 : (0 : ℝ) < (nt : ℝ) := by nlinarith
        have h2 : (nt : ℝ) < (z : ℝ) := by nlinarith
        exact ⟨(Rat.cast_lt (K := ℝ)).mp (by simpa using h1), (Rat.cast_lt (K := ℝ)).mp h2⟩

end OMA.P_mo_314983_R2_H2

theorem OMA.solution : OMA.R_mo_314983_R2.H2 := by
  dsimp only [OMA.R_mo_314983_R2.H2]
  intro n G B
  open OMA.S_mo_314983 OMA.P_mo_314983_R2_H2 in
  change (gen B ∧ ∀ i j k l u v, G.Adj i j → G.Adj k l → G.Adj u v →
      meet B i j k l → meet B i j u v → s(k, l) = s(u, v)) ↔
    gen B ∧ IsOnePlaneDrawing G (pos ∘ B)
  constructor
  · rintro ⟨hgen, huniq⟩
    refine ⟨hgen, injective_pos_comp hgen, ?_⟩
    intro e he
    refine Sym2.ind (fun i j => ?_) e he
    intro hij
    have hij_adj : G.Adj i j := by simpa [SimpleGraph.mem_edgeSet] using hij
    refine ⟨?_, ?_⟩
    · simpa [edgeInterior] using disjoint_openSegment_range hgen (G.ne_of_adj hij_adj)
    · rw [Set.ncard_le_one_iff (hs := Set.toFinite _)]
      intro f1 f2 hf1 hf2
      refine Sym2.ind (fun k l => ?_) f1 hf1
      intro hkl
      refine Sym2.ind (fun u v => ?_) f2 hf2
      intro huv
      have hkl_adj : G.Adj k l := by simpa [SimpleGraph.mem_edgeSet] using hkl.1
      have huv_adj : G.Adj u v := by simpa [SimpleGraph.mem_edgeSet] using huv.1
      have hm1 : meet B i j k l :=
        (meet_iff_openSegment_nonempty hgen (G.ne_of_adj hij_adj) (G.ne_of_adj hkl_adj)
          (Ne.symm hkl.2.1)).mpr (by simpa [edgeInterior] using hkl.2.2)
      have hm2 : meet B i j u v :=
        (meet_iff_openSegment_nonempty hgen (G.ne_of_adj hij_adj) (G.ne_of_adj huv_adj)
          (Ne.symm huv.2.1)).mpr (by simpa [edgeInterior] using huv.2.2)
      exact huniq i j k l u v hij_adj hkl_adj huv_adj hm1 hm2
  · rintro ⟨hgen, _, hdraw⟩
    refine ⟨hgen, ?_⟩
    intro i j k l u v hij hkl huv hm1 hm2
    have hij_mem : s(i, j) ∈ G.edgeSet := by simpa [SimpleGraph.mem_edgeSet] using hij
    have hcard := (hdraw s(i, j) hij_mem).2
    have hne1 : s(k, l) ≠ s(i, j) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hm1.1 h1.symm
      · exact hm1.2.2.1 h1.symm
    have hne2 : s(u, v) ≠ s(i, j) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hm2.1 h1.symm
      · exact hm2.2.2.1 h1.symm
    have hinter1 : (edgeInterior (pos ∘ B) s(i, j) ∩ edgeInterior (pos ∘ B) s(k, l)).Nonempty := by
      simpa [edgeInterior] using
        (meet_iff_openSegment_nonempty hgen (G.ne_of_adj hij) (G.ne_of_adj hkl)
          (Ne.symm hne1)).mp hm1
    have hinter2 : (edgeInterior (pos ∘ B) s(i, j) ∩ edgeInterior (pos ∘ B) s(u, v)).Nonempty := by
      simpa [edgeInterior] using
        (meet_iff_openSegment_nonempty hgen (G.ne_of_adj hij) (G.ne_of_adj huv)
          (Ne.symm hne2)).mp hm2
    have hf1 : s(k, l) ∈ {f ∈ G.edgeSet | f ≠ s(i, j) ∧
        (edgeInterior (pos ∘ B) s(i, j) ∩ edgeInterior (pos ∘ B) f).Nonempty} :=
      ⟨by simpa [SimpleGraph.mem_edgeSet] using hkl, hne1, hinter1⟩
    have hf2 : s(u, v) ∈ {f ∈ G.edgeSet | f ≠ s(i, j) ∧
        (edgeInterior (pos ∘ B) s(i, j) ∩ edgeInterior (pos ∘ B) f).Nonempty} :=
      ⟨by simpa [SimpleGraph.mem_edgeSet] using huv, hne2, hinter2⟩
    exact (Set.ncard_le_one_iff (hs := Set.toFinite _)).mp hcard hf1 hf2
