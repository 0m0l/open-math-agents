import OMAStatements.S_mo_435255
import Mathlib

-- Problem: mo-435255
-- Upstream: https://mathoverflow.net/questions/435255
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_435255
open OMA.S_mo_435255
abbrev V := Fin 3 → ℝ

lemma nn (a : V) : 0 ≤ norm3 a := Real.sqrt_nonneg _
lemma ns (a : V) : norm3 a ^ 2 = dot3 a a := by
  apply Real.sq_sqrt
  unfold dot3
  nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2)]

lemma gram (a b : V) :
    norm3 (cross3 a b)^2 = norm3 a^2 * norm3 b^2 - dot3 a b ^ 2 := by
  simp only [ns, dot3, cross3]
  ring

lemma addSq (a b : V) :
    norm3 (a+b)^2 = norm3 a^2 + norm3 b^2 + 2 * dot3 a b := by
  simp only [ns, dot3, Pi.add_apply]
  ring

lemma height (a b : V) (x : ℝ) (hx : 0 < x) (he : x = norm3 (a+b)) :
    x^2 + (2 * norm3 (cross3 a b) / x)^2 ≤ (norm3 a + norm3 b)^2 := by
  have h := addSq a b
  rw [← he] at h
  have ht : x^2 ≤ (norm3 a + norm3 b)^2 := by
    have hu : dot3 a b ≤ norm3 a * norm3 b := by
      nlinarith [gram a b, sq_nonneg (norm3 (cross3 a b)), mul_nonneg (nn a) (nn b)]
    linarith
  rw [div_pow, mul_pow, gram]
  apply le_of_sub_nonneg
  field_simp
  rw [show dot3 a b = (x^2 - norm3 a^2 - norm3 b^2)/2 by linarith]
  nlinarith only [mul_nonneg (sq_nonneg (norm3 a - norm3 b)) (sub_nonneg.mpr ht)]

lemma product (u v x h k : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (a : x^2 + h^2 ≤ u^2) (b : x^2 + k^2 ≤ v^2) :
    x^2 + h*k ≤ u*v := by
  have t := mul_le_mul a b (by positivity) (by positivity)
  nlinarith only [t, sq_nonneg (x*(h-k)), mul_nonneg hu hv, sq_nonneg (u*v - (x^2+h*k)),
    show 0 ≤ (u*v) from mul_nonneg hu hv]

lemma scaleSq (r : ℝ) (a : V) : norm3 (r • a)^2 = r^2 * norm3 a^2 := by
  simp only [ns, dot3, Pi.smul_apply, smul_eq_mul]
  ring

lemma bound (a b c : V) (D S : ℝ)
    (hd : dot3 a (cross3 b c) = D) (hp : 0 < D)
    (hs : 2*S = norm3 a + norm3 b + norm3 c + norm3 (a+b+c)) :
    6 * Real.sqrt 3 * D ≤ S^3 ∧
    (S^3 = 6 * Real.sqrt 3 * D →
      norm3 a + norm3 b = S ∧ 3 * norm3 (a+b)^2 = S^2) := by
  let x := norm3 (a+b)
  have hx : 0 < x := by
    have hz : dot3 (a+b) (cross3 b c) = D := by
      rw [← hd]
      simp only [dot3, cross3, Pi.add_apply]
      ring
    have t := gram (a+b) (cross3 b c)
    rw [hz] at t
    by_contra! h
    have z : norm3 (a+b) = 0 := le_antisymm h (nn _)
    rw [z, zero_pow (by decide : 2 ≠ 0), zero_mul] at t
    nlinarith [sq_nonneg (norm3 (cross3 (a+b) (cross3 b c)))]
  let d := a+b+c
  have hn : norm3 (-c) = norm3 c := by
    simp [norm3, dot3]
  have h := product _ _ _ _ _ (add_nonneg (nn a) (nn b)) (add_nonneg (nn d) (nn (-c)))
    (height a b x hx rfl) (height d (-c) x hx (by simp [d, x]))
  rw [hn] at h
  have cr : cross3 (cross3 a b) (cross3 d (-c)) = (-D) • (a+b) := by
    rw [← hd]
    funext i
    fin_cases i <;> simp [cross3, d, dot3] <;> ring
  have t := gram (cross3 a b) (cross3 d (-c))
  rw [cr, scaleSq] at t
  have g : D*x ≤ norm3 (cross3 a b) * norm3 (cross3 d (-c)) := by
    apply le_of_sq_le_sq _ (mul_nonneg (nn _) (nn _))
    unfold x
    nlinarith only [t, sq_nonneg (dot3 (cross3 a b) (cross3 d (-c)))]
  have l : x^3 + 4*D ≤ x * ((norm3 a + norm3 b)*(norm3 c + norm3 d)) := by
    field_simp at h
    apply le_of_mul_le_mul_left _ hx
    nlinarith only [h, g]
  have m : x^3 + 4*D + x*(norm3 a + norm3 b - S)^2 ≤ x*S^2 := by
    change 2*S = _ + norm3 d at hs
    rw [show norm3 c + norm3 d = 2*S - (norm3 a + norm3 b) by linarith] at l
    linarith
  have sp : 0 < S := by
    have s0 : 0 ≤ S := by linarith only [hs, nn a, nn b, nn c, nn (a+b+c)]
    by_contra! h0
    rw [le_antisymm h0 s0] at m
    linarith only [m, hp, pow_pos hx 3, mul_nonneg hx.le (sq_nonneg (norm3 a + norm3 b - 0))]
  let r := Real.sqrt 3
  have rp : 0 < r := by unfold r; positivity
  have rr : r^2 = 3 := Real.sq_sqrt (by norm_num)
  have f : (S-r*x)^2*(2*S+r*x) + 3*r*x*(norm3 a + norm3 b - S)^2 ≤
      2*(S^3-6*r*D) := by
    linear_combination 3*r*m + r*x^3*rr
  have z := mul_nonneg (sq_nonneg (S-r*x)) (show 0 ≤ 2*S+r*x by positivity)
  have w := mul_nonneg (show 0 ≤ 3*r*x by positivity) (sq_nonneg (norm3 a + norm3 b - S))
  change 6*r*D ≤ _ ∧ (S^3 = 6*r*D → _)
  refine ⟨by linarith, fun e => ?_⟩
  have p := (mul_eq_zero.mp ((le_antisymm z (by linarith)).symm)).resolve_right (by positivity)
  have q := (mul_eq_zero.mp ((le_antisymm w (by linarith)).symm)).resolve_left (by positivity)
  have y : S = r*x := by nlinarith only [p]
  exact ⟨by nlinarith only [q], by rw [y, mul_pow, rr]⟩

def G (a b c : V) (t u : ℝ) : Prop :=
  norm3 a^2 = t ∧ norm3 b^2 = t ∧ norm3 c^2 = t ∧
  dot3 a b = u ∧ dot3 b c = u ∧ dot3 c a = u

lemma cycle (a b c : V) : dot3 a (cross3 b c) = dot3 b (cross3 c a) := by
  simp only [dot3, cross3]
  ring

lemma dual (a b c : V) (t u : ℝ) (h : G a b c t u) :
    G (cross3 b c) (cross3 c a) (cross3 a b) (t*t-u^2) (u^2-t*u) := by
  have f (x y z : V) : dot3 (cross3 y z) (cross3 z x) =
      dot3 y z * dot3 z x - norm3 z^2 * dot3 x y := by
    simp only [ns, dot3, cross3]
    ring
  obtain ⟨ha,hb,hc,hab,hbc,hca⟩ := h
  simp [G, gram, f, ha,hb,hc,hab,hbc,hca, ← sq]

lemma inv (a b c : V) :
    cross3 (cross3 c a) (cross3 a b) = dot3 a (cross3 b c) • a := by
  funext i
  fin_cases i <;> simp [cross3, dot3] <;> ring

lemma determinant (a b c : V) :
    dot3 (cross3 b c) (cross3 (cross3 c a) (cross3 a b)) =
      dot3 a (cross3 b c)^2 := by
  rw [inv]
  unfold dot3
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

lemma normalG (a b c : V) (D S : ℝ)
    (hd : dot3 a (cross3 b c) = D) (hp : 0 < D)
    (hs : 2*S = norm3 a + norm3 b + norm3 c + norm3 (a+b+c))
    (e : S^3 = 6 * Real.sqrt 3 * D) :
    G a b c (S^2/4) (-(S^2/4)/3) := by
  obtain ⟨h,i⟩ := (bound a b c D S hd hp hs).2 e
  obtain ⟨j,k⟩ := (bound b c a D S ((cycle a b c).symm.trans hd) hp
    (by rw [show b+c+a = a+b+c by abel]; linarith)).2 e
  obtain ⟨l,m⟩ := (bound c a b D S ((cycle c a b).trans hd) hp
    (by rw [show c+a+b = a+b+c by abel]; linarith)).2 e
  rw [addSq] at i k m
  have A : norm3 a = S/2 := by linarith
  have B : norm3 b = S/2 := by linarith
  have C : norm3 c = S/2 := by linarith
  rw [A,B] at i
  rw [B,C] at k
  rw [C,A] at m
  unfold G
  rw [A,B,C]
  exact ⟨by ring, by ring, by ring, by linarith, by linarith, by linarith⟩

lemma recover (a b c : V) (t : ℝ) (hp : 0 < dot3 a (cross3 b c)^2)
    (h : G (cross3 b c) (cross3 c a) (cross3 a b) t (-t/3)) :
    ∃ r, G a b c r (r/2) := by
  have g := dual _ _ _ _ _ h
  let d := dot3 a (cross3 b c)
  rw [inv a b c, inv b c a, inv c a b, ← cycle a b c, cycle c a b] at g
  have f (x y : V) : dot3 (d • x) (d • y) = d^2 * dot3 x y := by
    simp only [dot3, Pi.smul_apply, smul_eq_mul]
    ring
  change G (d • a) (d • b) (d • c) _ _ at g
  simp only [G, scaleSq, f] at g
  obtain ⟨A,B,C,H,I,J⟩ := g
  change 0 < d^2 at hp
  refine ⟨norm3 a^2, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    apply mul_left_cancel₀ hp.ne' <;> linarith

lemma total (a b c : V) :
    norm3 (a+b+c)^2 = norm3 a^2 + norm3 b^2 + norm3 c^2 +
      2*(dot3 a b + dot3 b c + dot3 c a) := by
  simp only [ns, dot3, Pi.add_apply]
  ring

lemma regular (a b c : V) (t S : ℝ) (h : G a b c t (t/2))
    (hs : 2*S = norm3 (cross3 b c) + norm3 (cross3 c a) + norm3 (cross3 a b) +
      norm3 (cross3 b c + cross3 c a + cross3 a b)) :
    S^3 = 6 * Real.sqrt 3 * dot3 a (cross3 b c)^2 := by
  have det : dot3 a (cross3 b c)^2 =
      norm3 a^2*norm3 b^2*norm3 c^2 + 2*dot3 a b*dot3 b c*dot3 c a -
      norm3 a^2*dot3 b c^2 - norm3 b^2*dot3 c a^2 - norm3 c^2*dot3 a b^2 := by
    simp only [ns, dot3, cross3]
    ring
  obtain ⟨A,B,C,H,I,J⟩ := dual _ _ _ _ _ h
  obtain ⟨ha,hb,hc,hab,hbc,hca⟩ := h
  rw [ha,hb,hc,hab,hbc,hca] at det
  have tn : 0 ≤ t := ha ▸ sq_nonneg _
  let r := Real.sqrt 3
  have rp : 0 < r := by unfold r; positivity
  have rr : r^2 = 3 := Real.sq_sqrt (by norm_num)
  have f (x : V) (e : norm3 x^2 = t*t-(t/2)^2) : norm3 x = r*t/2 := by
    apply (sq_eq_sq₀ (nn _) (by positivity)).mp
    rw [div_pow, mul_pow, rr, e]
    ring
  rw [f _ A, f _ B, f _ C, f _ (by rw [total,A,B,C,H,I,J]; ring)] at hs
  rw [show S = r*t by linarith, mul_pow, show r^3 = 3*r by rw [pow_succ,rr], det]
  ring

abbrev P := Fin 4 → V
def Sym (p : P) := ∀ σ : Equiv.Perm (Fin 4), ∀ i j : Fin 4,
  norm3 (vecSub (p (σ i)) (p (σ j))) = norm3 (vecSub (p i) (p j))

noncomputable def edge (p : P) (i : Fin 4) := vecSub (p i) (p 0)

lemma diff (p : P) (i j : Fin 4) :
    norm3 (vecSub (p i) (p j))^2 = norm3 (edge p i)^2 + norm3 (edge p j)^2 -
      2 * dot3 (edge p i) (edge p j) := by
  simp only [ns, edge, dot3, vecSub]
  ring

lemma symG (p : P) (s : Sym p) :
    ∃ t, G (edge p 1) (edge p 2) (edge p 3) t (t/2) := by
  have B := s (Equiv.swap 1 2) 1 0
  have C := s (Equiv.swap 1 3) 1 0
  have H := s (Equiv.swap 0 2) 1 0
  have I := s (Equiv.swap 0 3) 2 0
  have J := s (Equiv.swap 0 1) 3 0
  norm_num at B C H I J
  change norm3 (edge p 2) = norm3 (edge p 1) at B
  change norm3 (edge p 3) = norm3 (edge p 1) at C
  have f (i j : Fin 4) (h : norm3 (vecSub (p i) (p j)) = norm3 (edge p i)) :
      dot3 (edge p i) (edge p j) = norm3 (edge p j)^2/2 := by
    have d := diff p i j
    rw [h] at d
    linarith
  refine ⟨_, rfl, by rw [B], by rw [C], ?_, ?_, f 3 1 J⟩
  · rw [f 1 2 H, B]
  · rw [f 2 3 I, C]

lemma Gsym (p : P) (t : ℝ) (g : G (edge p 1) (edge p 2) (edge p 3) t (t/2)) :
    Sym p := by
  obtain ⟨A,B,C,H,I,J⟩ := g
  have u := diff p 1 2
  have v := diff p 2 3
  have w := diff p 3 1
  rw [A,B,H] at u
  rw [B,C,I] at v
  rw [C,A,J] at w
  have flip (i j : Fin 4) :
      norm3 (vecSub (p i) (p j))^2 = norm3 (vecSub (p j) (p i))^2 := by
    simp only [ns, dot3, vecSub]
    ring
  have R : t + t - 2 * (t/2) = t := by ring
  rw [R] at u v w
  unfold edge at A B C
  have E (i j : Fin 4) (h : i ≠ j) : norm3 (vecSub (p i) (p j))^2 = t := by
    fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | skip
    all_goals
      first | assumption | rw [flip]; assumption
  intro σ i j
  by_cases e : i = j
  · subst j
    simp [norm3, dot3, vecSub]
  exact (sq_eq_sq₀ (nn _) (nn _)).mp ((E _ _ (σ.injective.ne e)).trans (E i j e).symm)

lemma area (p : P) :
    2*tetraArea p = norm3 (cross3 (edge p 2) (edge p 3)) +
      norm3 (cross3 (edge p 3) (edge p 1)) + norm3 (cross3 (edge p 1) (edge p 2)) +
      norm3 (cross3 (edge p 2) (edge p 3) + cross3 (edge p 3) (edge p 1) +
        cross3 (edge p 1) (edge p 2)) := by
  have f : cross3 (vecSub (p 2) (p 1)) (vecSub (p 3) (p 1)) =
      cross3 (edge p 2) (edge p 3) + cross3 (edge p 3) (edge p 1) +
      cross3 (edge p 1) (edge p 2) := by
    funext i
    fin_cases i <;> simp [cross3, edge, vecSub] <;> ring
  unfold tetraArea triArea
  rw [f]
  unfold edge
  ring

lemma vol (p : P) : 216 * Real.sqrt 3 * tetraVol p^2 =
    6 * Real.sqrt 3 * dot3 (edge p 1) (cross3 (edge p 2) (edge p 3))^2 := by
  unfold tetraVol edge
  rw [div_pow, sq_abs]
  ring

lemma sufficient (p : P) (s : Sym p) :
    tetraArea p^3 = 216 * Real.sqrt 3 * tetraVol p^2 := by
  obtain ⟨t,g⟩ := symG p s
  rw [vol]
  exact regular _ _ _ _ _ g (area p)

lemma necessary (p : P) (hp : 0 < tetraVol p) :
    216 * Real.sqrt 3 * tetraVol p^2 ≤ tetraArea p^3 ∧
    (tetraArea p^3 = 216 * Real.sqrt 3 * tetraVol p^2 → Sym p) := by
  have pos : 0 < dot3 (edge p 1) (cross3 (edge p 2) (edge p 3))^2 := by
    apply sq_pos_of_ne_zero
    unfold edge
    intro h
    unfold tetraVol at hp
    simp [h] at hp
  rw [vol]
  refine ⟨(bound _ _ _ _ _ (determinant _ _ _) pos (area p)).1, fun e => ?_⟩
  obtain ⟨t,g⟩ := recover _ _ _ _ pos (normalG _ _ _ _ _ (determinant _ _ _) pos (area p) e)
  exact Gsym p t g

end OMA.Aux_mo_435255

open OMA.Aux_mo_435255 OMA.S_mo_435255 in
theorem OMA.solution : type_of% @OMA.S_mo_435255.main := by
  refine ⟨fun p => ?_, fun p hp => ⟨(necessary p hp).2, sufficient p⟩, ?_⟩
  · by_cases h : 0 < tetraVol p
    · exact (necessary p h).1
    have z : tetraVol p = 0 := le_antisymm (le_of_not_gt h) (by unfold tetraVol; positivity)
    rw [z]
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero]
    unfold tetraArea triArea norm3
    positivity
  · let p : P := fun i j => if i.val = 0 ∨ i.val = j.val + 1 then 0 else 1
    refine ⟨p, ?_, sufficient p (Gsym p 2 ?_)⟩
    · norm_num [tetraVol, p, dot3, cross3, vecSub]
      decide
    · simp only [G, ns]
      norm_num [edge, p, dot3, vecSub]
      norm_num [show (2 : Fin 4) ≠ 0 by decide, show (3 : Fin 4) ≠ 0 by decide]
