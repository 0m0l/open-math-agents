import OMAStatements.S_mo_123580

/-!
# The minimum degree and the equality case

Source: https://mathoverflow.net/questions/123580/blowing-up-a-projective-surface
Credit: @Cameron-Lyons

Use the birational convention confirmed in the question's comments.
Over C the answer for a center disjoint from the embedded blowup is
never. The image has a singular curve. For a rational projection the
image has at worst ADE singularities exactly when the moving system
recovers the original embedding after blowing down. It is then smooth.

Here is the geometric dictionary for the intersection calculation.
Let f : W → Z be the resolved morphism. The system L on W is the
pullback of a plane. In the orthogonal total transform basis,
K_W.L = (d-4)a + ∑ mᵢ and L² = s - ∑ mᵢ². Hodge index on X gives
d s ≤ a². Riemann-Roch and invariance under blowup give resolved.
For Q = f_*O_W/O_Z, q(t) = h⁰(Q(t)). Its support has dimension at
most one. R¹f_*O_W has zero-dimensional support of length l and the
higher direct images vanish. The exact sequence, projection formula,
Leray and Serre vanishing give projectionData.

In the ADE case f_*O_W = O_Z and R¹f_*O_W = 0 by rationality.
The equality original forces D numerically equal to H by Hodge index.
On a smooth hypersurface in complex projective three-space numerical
triviality implies linear triviality by Lefschetz, the exponential
sequence and Hodge index. Thus L comes from H. The four independent
sections exhaust its four-dimensional space, and Z is the smooth X
up to projective coordinates. This occurs with a fixed divisor by
multiplying the hyperplane system by a section of H-E in 2H-E.

For a disjoint center L is ample on the blowup. The map is finite,
l = 0 and the original exceptional curve has positive L-degree.
Growth of q forces one-dimensional support in the singular locus.
The graph of projection from the point embeds the blowup in P³ × P².
Taking the Segre-Veronese polarization (n-1,1) realizes nH-E, n ≥ 2.
A general linear projection to P³ is birational since a general center
misses the surface and identifies at most a one-dimensional family of
distinct pairs (codimension three for meeting a fixed secant line).
The verified degree formula gives d n² - 1.
-/

namespace OMA.S_mo_123580

open Function Filter Set
open scoped Classical BigOperators

noncomputable section

/-! ## Recovering the degree by second differences -/

def defect {k : ℕ} (P : DataSet k) :=
  (P.e : ℤ)*((P.e : ℤ)-4)-canonicalDegree P

lemma expand_eq {k : ℕ} (P : DataSet k) (t : ℕ)
    (ht : hypersurface P.e t + 2*(P.q t : ℤ) = resolved P t + 2*(P.l : ℤ)) :
    2*(P.q t : ℤ) = (movingSquare P-P.e)*(t : ℤ)^2 +
      defect P*t + 2*(pg P.d - pg P.e + P.l) := by
  unfold hypersurface resolved at ht
  unfold defect
  linarith

lemma degree {k : ℕ} {P : DataSet k} (hp : projectionData P) :
    (P.e : ℤ) = movingSquare P := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hp.2.2.2.2
  have h0 := expand_eq _ _ (hN N (by omega)).1
  have h1 := expand_eq _ _ (hN (N+1) (by omega)).1
  have h2 := expand_eq _ _ (hN (N+2) (by omega)).1
  have h : (P.q (N+2) : ℤ) + P.q N = 2*(P.q (N+1) : ℤ) := by
    exact_mod_cast (hN N (by omega)).2
  push_cast at h1 h2
  linarith

lemma linear_formula {k : ℕ} {P : DataSet k} (hp : projectionData P) :
    ∀ᶠ t : ℕ in atTop,
      2*(P.q t : ℤ) = defect P*t + 2*(pg P.d - pg P.e + P.l) := by
  apply hp.2.2.2.2.mono
  intro t ht
  simpa only [← degree hp,sub_self,zero_mul,zero_add] using expand_eq _ _ ht.1

/-! ## The linear coefficient of the normalization quotient -/

lemma slope {k : ℕ} {P : DataSet k} (hp : projectionData P) :
    ∀ᶠ t : ℕ in atTop, 2*((P.q (t+1) : ℤ)-P.q t) = defect P := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (linear_formula hp)
  refine eventually_atTop.mpr ⟨N,?_⟩
  intro t ht
  have h := hN (t+1) (by omega)
  push_cast at h
  linarith [hN t ht]

lemma defect_nonneg {k : ℕ} {P : DataSet k} (hp : projectionData P) :
    0 ≤ defect P := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (linear_formula hp)
  by_contra hn
  let c := 2*(pg P.d - pg P.e + P.l)
  let t := N + c.toNat + 1
  have h : 2*(P.q t : ℤ) = defect P*t + c := hN t (by unfold t; omega)
  have ht : c < (t : ℤ) := by unfold t; omega
  have hm := mul_le_mul_of_nonneg_right (show defect P ≤ -1 by omega)
    (Int.natCast_nonneg t)
  linarith [Int.natCast_nonneg (P.q t)]

lemma pg_strict {d e : ℕ} (hd : 5 < d) (he : d < e) : pg d < pg e := by
  have h₁ : 0 < Nat.choose (d-1) 2 := Nat.choose_pos (by omega)
  have h₂ := Nat.choose_le_choose 3 (show d-1+1 ≤ e-1 by omega)
  rw [Nat.choose_succ_succ] at h₂
  change (d-1).choose 2 + (d-1).choose 3 ≤ (e-1).choose 3 at h₂
  unfold pg
  omega

/-! ## Rigidity at or below the original degree -/

lemma lower {k : ℕ} {P : DataSet k} (hp : projectionData P) (he : P.e ≤ P.d) :
    (P.e : ℤ) ≤ P.a := by
  have he' : (P.e : ℤ) ≤ P.d := by exact_mod_cast he
  have hs : (P.e : ℤ) ≤ P.s := by
    rw [degree hp,movingSquare]
    exact sub_le_self _ (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have h := calc
    (P.e : ℤ)^2 = (P.e : ℤ)*P.e := sq _
    _ ≤ (P.d : ℤ)*P.s := mul_le_mul he' hs (by positivity) (by positivity)
    _ ≤ (P.a : ℤ)^2 := hp.2.2.2.1
  nlinarith [Int.natCast_nonneg P.a]

lemma rigid {k : ℕ} {P : DataSet k} (hp : projectionData P) (he : P.e ≤ P.d) :
    P.e = P.d ∧ original P := by
  have h := defect_nonneg hp
  unfold defect canonicalDegree at h
  have ha := lower hp he
  have hd : (0 : ℤ) < (P.d : ℤ)-4 := by have := hp.1; omega
  have ho : (0 : ℤ) < P.e := by exact_mod_cast hp.2.1
  have hz : 0 ≤ ∑ i, (P.m i : ℤ) := Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
  have ha' := mul_le_mul_of_nonneg_left ha hd.le
  have he' : (P.e : ℤ) ≤ P.d := by exact_mod_cast he
  have eq : (P.e : ℤ) = P.d := by
    by_contra hne
    linarith [mul_lt_mul_of_pos_right (lt_of_le_of_ne he' hne) ho]
  have ea : (P.e : ℤ) = P.a := by
    by_contra hne
    have hb := mul_lt_mul_of_pos_left (lt_of_le_of_ne ha hne) hd
    rw [← eq] at hb h
    linarith
  have hs : (∑ i, (P.m i : ℤ)) = 0 := by
    rw [← eq,← ea] at h
    linarith
  have hm : ∀ i, P.m i = 0 := by
    intro i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Int.natCast_nonneg (P.m i))).mp hs i (Finset.mem_univ _)
    exact_mod_cast hi
  have hl := degree hp
  simp [movingSquare,hm] at hl
  exact ⟨by omega,by omega,by omega,hm⟩

/-! ## The classification and the singular curve obstruction -/

lemma classify {k : ℕ} {P : DataSet k} (hp : projectionData P) : classification P := by
  have hd : P.d ≤ P.e := le_of_not_gt fun h => h.ne (rigid hp h.le).1
  have hi : P.e = P.d ↔ original P := by
    refine ⟨fun h => (rigid hp h.le).2,?_⟩
    rintro ⟨_,hs,hm⟩
    have hv := degree hp
    simp [movingSquare,hs,hm] at hv
    exact hv
  have he : pg P.d = pg P.e ↔ original P := by
    rw [← hi]
    exact ⟨fun h => by_contra fun hn =>
      (pg_strict hp.1 (lt_of_le_of_ne hd (Ne.symm hn))).ne h,fun h => congrArg pg h.symm⟩
  refine ⟨degree hp,hd,hi,he,?_,slope hp,?_⟩
  · rintro ⟨hl,hq⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((linear_formula hp).and hq)
    obtain ⟨h0,h₀⟩ := hN N (by omega)
    obtain ⟨h1,h₁⟩ := hN (N+1) (by omega)
    rw [h₀,hl] at h0
    rw [h₁,hl] at h1
    push_cast at h0 h1
    apply he.mp
    have h : defect P = 0 := by linarith
    rw [h] at h0
    linarith
  · rintro ⟨i,hm⟩ hl
    have hgt : P.d < P.e := lt_of_le_of_ne hd fun hg =>
      hm.ne ((hi.mp hg.symm).2.2 i).symm
    have hh : 0 < defect P := by
      by_contra hn
      have h0 := le_antisymm (not_lt.mp hn) (defect_nonneg hp)
      obtain ⟨t,ht⟩ := (linear_formula hp).exists
      rw [hl,h0] at ht
      push_cast at ht
      linarith [Int.natCast_nonneg (P.q t),pg_strict hp.1 hgt]
    refine ⟨hgt,(slope hp).mono ?_⟩
    intro t ht
    omega

/-! ## The original system and the graph embeddings -/

lemma identity_example (d : ℕ) (hd : 5 < d) :
    ∃ B : DataSet 1, B.d = d ∧ projectionData B ∧ original B ∧ zeroDefects B := by
  let B : DataSet 1 := ⟨d,d,d,d,fun _ => 0,0,fun _ => 0⟩
  refine ⟨B,rfl,⟨hd,by change 0 < d; omega,by change 0 < d; omega,?_,?_⟩,
    ⟨rfl,rfl,fun _ => rfl⟩,rfl,Eventually.of_forall fun _ => rfl⟩
  · change (d : ℤ)*d ≤ (d : ℤ)^2
    exact le_of_eq (sq _).symm
  · apply Eventually.of_forall
    intro t
    simp [B,hypersurface,resolved,movingSquare,canonicalDegree]

lemma even_slope (d n e : ℤ) (he : e+1 = d*n^2) :
    Even (e*(e-4)-((d-4)*(d*n)+1)) := by
  rw [show e = d*n^2-1 by omega]
  have h4 : Even (4 : ℤ) := ⟨2,rfl⟩
  have h2 : (2 : ℕ) ≠ 0 := by decide
  simp only [Int.even_sub,Int.even_add,Int.even_mul,Int.even_pow,h4]
  have h1 := Int.not_even_one
  tauto

lemma positive_slope (d n e : ℤ) (hd : 5 < d) (hn : 2 ≤ n) (he : e+1 = d*n^2) :
    0 < e*(e-4)-((d-4)*(d*n)+1) := by
  have hm : d*n ≥ 2*d := by nlinarith
  have hq : 2*n ≤ n^2 := by nlinarith
  have hl : d*n < e := by nlinarith [mul_le_mul_of_nonneg_left hq (by omega : 0 ≤ d)]
  have he' : d < e := by omega
  nlinarith [mul_le_mul_of_nonneg_left hl.le (by omega : 0 ≤ d-4)]

lemma make_length (d e : ℕ) (b : ℤ)
    (hpos : 0 < (e : ℤ)*(e-4)-b) (hev : Even ((e : ℤ)*(e-4)-b)) :
    ∃ q : ℕ → ℕ, ∀ᶠ t : ℕ in atTop,
      hypersurface e t + 2*(q t : ℤ) =
        2*(1+pg d) + (e : ℤ)*t^2 - b*t ∧
      q (t+2) + q t = 2*q (t+1) := by
  obtain ⟨s,hs⟩ := hev
  have hs' : 1 ≤ s := by omega
  let b₀ := pg d - pg e
  let q : ℕ → ℕ := fun n => (s*n + b₀).toNat
  have heq : ∀ n ≥ (-b₀).toNat, (q n : ℤ) = s*n + b₀ := by
    intro n hn
    exact Int.toNat_of_nonneg (by
      have hx : -b₀ ≤ (n : ℤ) := Int.toNat_le.mp hn
      linarith [mul_le_mul_of_nonneg_right hs' (Int.natCast_nonneg n)])
  refine ⟨q,eventually_atTop.mpr ⟨(-b₀).toNat,?_⟩⟩
  intro n hn
  constructor
  · rw [heq _ hn]
    unfold hypersurface b₀
    linarith [congrArg (fun x : ℤ => x*(n : ℤ)) hs]
  · have h0 := heq n hn
    have h1 := heq (n+1) (by omega)
    have h2 := heq (n+2) (by omega)
    push_cast at h1 h2
    have h : (q (n+2) : ℤ) + q n = 2*(q (n+1) : ℤ) := by linarith
    exact_mod_cast h

lemma examples (d : ℕ) (hd : 5 < d) (n : ℕ) (hn : 2 ≤ n) :
    ∃ B : DataSet 1, projectionData B ∧ graphSystem d n B ∧ B.e+1 = d*n^2 := by
  let e := d*n^2-1
  have hne : n ≤ d*n^2 := le_trans (by nlinarith : n ≤ n^2)
    (Nat.le_mul_of_pos_left _ (by omega))
  have he : e+1 = d*n^2 := by unfold e; omega
  have h : (e : ℤ)+1 = (d : ℤ)*(n : ℤ)^2 := by exact_mod_cast he
  obtain ⟨q,hq⟩ := make_length d e (((d : ℤ)-4)*(d*n)+1)
    (positive_slope _ _ _ (by omega) (by omega) h) (even_slope _ _ _ h)
  let B : DataSet 1 := ⟨d,e,d*n,(d : ℤ)*n^2,fun _ => 1,0,q⟩
  refine ⟨B,⟨hd,?_,?_,?_,?_⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,he⟩
  · change 0 < e; omega
  · change 0 < d*n; exact Nat.mul_pos (by omega) (by omega)
  · change (d : ℤ)*((d : ℤ)*n^2) ≤ (↑(d*n) : ℤ)^2
    push_cast
    exact le_of_eq (by ring)
  · apply hq.mono
    intro t ht
    refine ⟨?_,ht.2⟩
    simpa [B,resolved,movingSquare,canonicalDegree,Fin.sum_univ_one,← h] using ht.1

lemma arbitrary (d : ℕ) (hd : 5 < d) (N : ℕ) :
    ∃ n : ℕ, 2 ≤ n ∧ ∃ B : DataSet 1, projectionData B ∧ graphSystem d n B ∧ N < B.e := by
  obtain ⟨B,hB,hg,he⟩ := examples d hd (N+2) (by omega)
  refine ⟨N+2,by omega,B,hB,hg,?_⟩
  have hh := Nat.le_mul_of_pos_left ((N+2)^2) (by omega : 0 < d)
  nlinarith

end

end OMA.S_mo_123580

open OMA.S_mo_123580

theorem OMA.solution : type_of% @OMA.S_mo_123580.main := by
  exact ⟨fun _ _ h => classify h,fun d hd =>
    ⟨identity_example d hd,examples d hd,arbitrary d hd⟩⟩
