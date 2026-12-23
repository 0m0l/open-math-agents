import OMAReductions.R_arxiv_2303_09513_R1

/-!
For squarefree squared distances 2k, Noble proved four colors are needed if k has
no prime factor congruent to 2 modulo 3. The other class is triangle-free.
The hypotheses below ask for finite rational obstructions in the two classes.
We remove the cases k=17 and k=33 by verifying two realizations of the 25-vertex
graph in Figure 6 of Joe and Noble, https://arxiv.org/abs/2303.09513 .
-/

namespace OMA.R_arxiv_2303_09513_R1_H1_R1

open OMA.S_arxiv_2303_09513

private abbrev Point := Fin 3 → ℚ

private def AtDistance (n : ℕ) (a b : Point) : Prop :=
  (a 0 - b 0)^2 + (a 1 - b 1)^2 + (a 2 - b 2)^2 = n

private def Obstruction (n : ℕ) : Prop :=
  ∃ (m : ℕ) (v : Fin m → Point), ∀ c : Fin m → Fin 3,
    ∃ i j, AtDistance n (v i) (v j) ∧ c i = c j

private theorem adj_of_distance {n : ℕ} (hn : 0 < n) {a b : Point}
    (h : AtDistance n a b) : (distGraph (Real.sqrt (n : ℝ))).Adj a b := by
  simp only [distGraph, SimpleGraph.fromRel_adj]
  refine ⟨?_, Or.inl ?_⟩
  · intro hab
    subst b
    have hz : (n : ℚ) = 0 := by simpa [AtDistance] using h.symm
    exact (ne_of_gt hn) (by exact_mod_cast hz)
  · rw [Real.sq_sqrt (by positivity), Fin.sum_univ_three]
    unfold AtDistance at h
    exact_mod_cast h

private theorem obstruction_ne_three {n : ℕ} (hn : 0 < n) (h : Obstruction n) :
    (distGraph (Real.sqrt (n : ℝ))).chromaticNumber ≠ 3 := by
  intro hc
  obtain ⟨c⟩ := (SimpleGraph.chromaticNumber_le_iff_colorable (n := 3)).mp hc.le
  obtain ⟨m, v, hv⟩ := h
  obtain ⟨i, j, hd, he⟩ := hv (fun i => c (v i))
  exact c.valid (adj_of_distance hn hd) he

private def Configuration (n : ℕ) (v x y z q : Fin 5 → Point) : Prop :=
  ∀ i, AtDistance n (v i) (v (i+1)) ∧
    (AtDistance n (x i) (v (i-1)) ∧ AtDistance n (x i) (v (i+1))) ∧
    (AtDistance n (y i) (v (i-1)) ∧ AtDistance n (y i) (v (i+1))) ∧
    (AtDistance n (z i) (v (i-1)) ∧ AtDistance n (z i) (v (i+1))) ∧
    AtDistance n (q i) (x (i-1)) ∧ AtDistance n (q i) (y i) ∧
    AtDistance n (q i) (z (i+1))

private theorem cycle_colors : ∀ f : Fin 5 → Fin 3, (∀ i, f i ≠ f (i+1)) →
    ∃ i, f ((i-1)-1) ≠ f ((i-1)+1) ∧ f (i-1) ≠ f (i+1) ∧
      f ((i+1)-1) ≠ f ((i+1)+1) := by decide +kernel

private theorem third_color : ∀ a b c d : Fin 3,
    a ≠ b → c ≠ a → c ≠ b → d ≠ a → d ≠ b → c = d := by decide +kernel

private theorem fourth_color : ∀ a b c d : Fin 3,
    a ≠ b → b ≠ c → a ≠ c → d ≠ a → d ≠ b → d ≠ c → False := by decide +kernel

private theorem configuration_ne_three {n : ℕ} (hn : 0 < n)
    (v x y z q : Fin 5 → Point) (h : Configuration n v x y z q) :
    (distGraph (Real.sqrt (n : ℝ))).chromaticNumber ≠ 3 := by
  intro hc
  obtain ⟨c⟩ := (SimpleGraph.chromaticNumber_le_iff_colorable (n := 3)).mp hc.le
  let f := fun j => c (v j)
  have diff {a b : Point} (hd : AtDistance n a b) : c a ≠ c b :=
    c.valid (adj_of_distance hn hd)
  have next (j : Fin 5) : f j ≠ f (j+1) := diff (h j).1
  have prev (j : Fin 5) : f j ≠ f (j-1) := by simpa using (next (j-1)).symm
  have forced (j : Fin 5) (p : Point) (hpair : AtDistance n p (v (j-1)) ∧
      AtDistance n p (v (j+1))) (hcol : f (j-1) ≠ f (j+1)) : c p = f j :=
    third_color _ _ _ _ hcol (diff hpair.1) (diff hpair.2) (prev j) (next j)
  obtain ⟨i, hL, hM, hR⟩ := cycle_colors f next
  have hx := forced (i-1) _ (h (i-1)).2.1 hL
  have hy := forced i _ (h i).2.2.1 hM
  have hz := forced (i+1) _ (h (i+1)).2.2.2.1 hR
  obtain ⟨_, _, _, _, hqx, hqy, hqz⟩ := h i
  exact fourth_color _ _ _ _ (prev i).symm (next i) hM
    (hx ▸ diff hqx) (hy ▸ diff hqy) (hz ▸ diff hqz)

-- Joe and Noble, Appendix. X4=(0,5,3), and the shared denominator of Q4 is 111.
private def v34 : Fin 5 → Point :=
  ![![0, 0, 0],
    ![-5, 0, 3],
    ![-8, 5, 3],
    ![-4, 2, 0],
    ![-4, -3, 3]]

private def x34 : Fin 5 → Point :=
  ![![-36/7, -12/7, 60/7],
    ![-39/7, -1/7, 12/7],
    ![-16/3, 17/3, 13/3],
    ![-64/7, -4/7, 30/7],
    ![0, 5, 3]]

private def y34 : Fin 5 → Point :=
  ![![-9/13, -3/13, -12/13],
    ![-3, 5, 0],
    ![-11/3, -11/3, -4/3],
    ![-8/3, 8/3, 8/3],
    ![-5/3, 5/3, 16/3]]

private def z34 : Fin 5 → Point :=
  ![![-108/11, -36/11, 36/11],
    ![-39/7, -1/7, 12/7],
    ![-16/3, 17/3, 13/3],
    ![-80/9, -4/9, 44/9],
    ![0, 5, 3]]

private def q34 : Fin 5 → Point :=
  ![![-159/227, -106/227, 1113/227],
    ![-2613/803, 236/803, 2757/803],
    ![-429/61, -344/61, 3],
    ![-375/103, 724/103, -111/103],
    ![-460/111, -395/111, 509/111]]

theorem distance34_ne_three : (distGraph (Real.sqrt 34)).chromaticNumber ≠ 3 := by
  apply configuration_ne_three (n := 34) (by decide) v34 x34 y34 z34 q34
  unfold Configuration AtDistance
  decide +kernel

-- Joe and Noble, Appendix. Y2 has positive last coordinate, and the listed Q2 below is a common point of the three required spheres.
private def v66 : Fin 5 → Point :=
  ![![0, 0, 0],
    ![4, 7, 1],
    ![-1, 11, 6],
    ![4, 6, 2],
    ![-4, 7, 1]]

private def x66 : Fin 5 → Point :=
  ![![0, 2, -4],
    ![13/3, 20/3, 5/3],
    ![-11/3, 25/3, 10/3],
    ![-167/307, 912/307, 2195/307],
    ![-4/45, 19/9, 353/45]]

private def y66 : Fin 5 → Point :=
  ![![0, 8, 8],
    ![4/93, 743/93, -137/93],
    ![215/33, 394/33, 229/33],
    ![-36/5, 72/5, 2],
    ![20/3, 5/3, -13/3]]

private def z66 : Fin 5 → Point :=
  ![![0, 2, -4],
    ![-5, 4, 5],
    ![-387/97, 719/97, 234/97],
    ![380/129, 536/129, 530/129],
    ![-104/27, 193/27, 7/27]]

private def q66 : Fin 5 → Point :=
  ![![829/491, 2565/491, 272/491],
    ![-7, 6, -5],
    ![1207/113, 563/113, 2186/339],
    ![4643/11837, 165532/11837, -10191/11837],
    ![1061/307, -623/307, 660/307]]

theorem distance66_ne_three : (distGraph (Real.sqrt 66)).chromaticNumber ≠ 3 := by
  apply configuration_ne_three (n := 66) (by decide) v66 x66 y66 z66 q66
  unfold Configuration AtDistance
  decide +kernel

/-- Finite obstructions for the class with no odd prime divisor congruent to 2 modulo 3. -/
def H1 : Prop := ∀ k : ℕ, 3 ≤ k → Squarefree (2*k) → k%4 = 1 →
  (∀ p : ℕ, p.Prime → p ∣ k → p%3 ≠ 2) → Obstruction (2*k)

/-- Finite obstructions for the remaining triangle-free cases. -/
def H2 : Prop := ∀ k : ℕ, 3 ≤ k → Squarefree (2*k) → k%4 = 1 → k ≠ 17 → k ≠ 33 →
  (∃ p : ℕ, p.Prime ∧ p ∣ k ∧ p%3 = 2) → Obstruction (2*k)

theorem main : H1 → H2 → OMA.R_arxiv_2303_09513_R1.H1 := by
  intro first second k hk hsf hmod
  by_cases h17 : k = 17
  · subst k
    exact distance34_ne_three
  by_cases h33 : k = 33
  · subst k
    exact distance66_ne_three
  apply obstruction_ne_three (by omega)
  by_cases hp : ∃ p : ℕ, p.Prime ∧ p ∣ k ∧ p%3 = 2
  · exact second k hk hsf hmod h17 h33 hp
  · exact first k hk hsf hmod fun p hpr hd hres => hp ⟨p, hpr, hd, hres⟩

end OMA.R_arxiv_2303_09513_R1_H1_R1
