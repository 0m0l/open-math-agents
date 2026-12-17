import OMAStatements.S_mo_109537

/-!
Reflection in the horizontal midline pairs crossing configurations at
criticality. Vertical pivotal edges contribute opposite signs in the pair,
while horizontal pivotal edges retain their signs. It suffices to study the
horizontal signed count in squares and in rectangles of fixed aspect ratio
greater than one.

Problem source: DmitryZ, https://mathoverflow.net/questions/109537
-/

namespace OMA.R_mo_109537_R1

open OMA.S_mo_109537 Filter
open scoped BigOperators

set_option maxHeartbeats 800000 in
private theorem horizontal_mean_eq (w h : ℕ) :
    expectedSignedCount w h = (by
      classical
      let crossings := (grid w h).edgeFinset.powerset.filter (fun ω => Crosses ω)
      exact (∑ ω ∈ crossings, ((∑ u : Vertex w h, ∑ v : Vertex w h,
        if OrientedPivotal ω u v then
          if u.1.val < v.1.val then (1 : ℤ)
          else if v.1.val < u.1.val then -1 else 0
        else 0 : ℤ) : ℝ)) / (crossings.card : ℝ)) := by
  classical
  let ρ : Vertex w h ≃ Vertex w h := (Equiv.refl _).prodCongr Fin.revPerm
  let edge : Sym2 (Vertex w h) ↪ Sym2 (Vertex w h) := ρ.toEmbedding.sym2Map
  let reflect (ω : Configuration w h) := ω.map edge
  let crossings := (grid w h).edgeFinset.powerset.filter (fun ω => Crosses ω)
  have hfst (u : Vertex w h) : (ρ u).1.val = u.1.val := rfl
  have hinv (u : Vertex w h) : ρ (ρ u) = u :=
    Prod.ext rfl (Fin.rev_rev _)
  have hmap (u v : Vertex w h) : edge s(u, v) = s(ρ u, ρ v) := rfl
  have hedgeInv (e : Sym2 (Vertex w h)) : edge (edge e) = e := by
    induction e using Sym2.inductionOn with
    | hf u v => simp only [hmap, hinv]
  have hreflectInv (ω : Configuration w h) : reflect (reflect ω) = ω := by
    ext e
    have he : edge (edge e) ∈ reflect (reflect ω) ↔ e ∈ ω :=
      (Finset.mem_map' edge).trans (Finset.mem_map' edge)
    simpa only [hedgeInv] using he
  have hmem (ω : Configuration w h) (u v : Vertex w h) :
      s(ρ u, ρ v) ∈ reflect ω ↔ s(u, v) ∈ ω :=
    show edge s(u, v) ∈ ω.map edge ↔ s(u, v) ∈ ω from Finset.mem_map' edge
  have herase (ω : Configuration w h) (u v : Vertex w h) :
      reflect (ω.erase s(u, v)) = (reflect ω).erase s(ρ u, ρ v) :=
    Finset.map_erase edge ω s(u, v)
  have hreach (ω : Configuration w h) (u v : Vertex w h) :
      (openGraph (reflect ω)).Reachable (ρ u) (ρ v) ↔ (openGraph ω).Reachable u v := by
    let iso : (openGraph ω) ≃g (openGraph (reflect ω)) :=
      { ρ with
        map_rel_iff' := by
          intro a b
          change (openGraph (reflect ω)).Adj (ρ a) (ρ b) ↔ (openGraph ω).Adj a b
          simp only [openGraph, SimpleGraph.fromEdgeSet_adj, Finset.mem_coe,
            hmem, ne_eq, ρ.injective.eq_iff] }
    exact SimpleGraph.Iso.reachable_iff (φ := iso)
  have hcross (ω : Configuration w h) : Crosses (reflect ω) ↔ Crosses ω := by
    unfold Crosses
    refine ρ.surjective.exists₂.trans ?_
    simp only [hfst, hreach]
  have hleft (ω : Configuration w h) (u : Vertex w h) :
      (∃ l : Vertex w h, l.1.val = 0 ∧ (openGraph (reflect ω)).Reachable l (ρ u)) ↔
        ∃ l : Vertex w h, l.1.val = 0 ∧ (openGraph ω).Reachable l u := by
    refine ρ.surjective.exists.trans ?_
    simp only [hfst, hreach]
  have hright (ω : Configuration w h) (v : Vertex w h) :
      (∃ r : Vertex w h, r.1.val = w ∧ (openGraph (reflect ω)).Reachable (ρ v) r) ↔
        ∃ r : Vertex w h, r.1.val = w ∧ (openGraph ω).Reachable v r := by
    refine ρ.surjective.exists.trans ?_
    simp only [hfst, hreach]
  have hpiv (ω : Configuration w h) (u v : Vertex w h) :
      OrientedPivotal (reflect ω) (ρ u) (ρ v) ↔ OrientedPivotal ω u v := by
    unfold OrientedPivotal
    simp only [← herase, hmem, hcross, hleft, hright]

  have hsumRev (i : Fin (h + 1)) : i.rev.val + i.val = h := by
    have hi := i.isLt
    rw [Fin.val_rev]
    omega
  have hadj (u v : Vertex w h) : (grid w h).Adj (ρ u) (ρ v) ↔ (grid w h).Adj u v := by
    have hd : Nat.dist u.2.rev.val v.2.rev.val = Nat.dist u.2.val v.2.val := by
      rw [Nat.dist_comm u.2.val v.2.val]
      exact Nat.dist_eq_intro ((hsumRev u.2).trans (hsumRev v.2).symm)
    change Nat.dist u.1.val v.1.val + Nat.dist u.2.rev.val v.2.rev.val = 1 ↔
      Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val = 1
    rw [hd]
  have hedgeGrid (e : Sym2 (Vertex w h)) :
      edge e ∈ (grid w h).edgeFinset ↔ e ∈ (grid w h).edgeFinset := by
    induction e using Sym2.inductionOn with
    | hf u v =>
      simpa only [hmap, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using hadj u v
  have hclosed (ω : Configuration w h) (hω : ω ∈ crossings) : reflect ω ∈ crossings := by
    have hω' : ω ∈ (grid w h).edgeFinset.powerset ∧ Crosses ω := Finset.mem_filter.mp hω
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, (hcross ω).mpr hω'.2⟩
    intro e he
    change e ∈ ω.map edge at he
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp he
    exact (hedgeGrid f).mpr ((Finset.mem_powerset.mp hω'.1) hf)

  let radial (ω : Configuration w h) (u v : Vertex w h) : ℤ :=
    if OrientedPivotal ω u v then
      if squaredRadius u < squaredRadius v then 1 else -1
    else 0
  let horizontal (ω : Configuration w h) (u v : Vertex w h) : ℤ :=
    if OrientedPivotal ω u v then
      if u.1.val < v.1.val then 1 else if v.1.val < u.1.val then -1 else 0
    else 0
  have hpair (ω : Configuration w h) (hω : ω ∈ crossings) (u v : Vertex w h) :
      radial ω u v + radial (reflect ω) (ρ u) (ρ v) = 2 * horizontal ω u v := by
    by_cases hp : OrientedPivotal ω u v
    · have hp' := (hpiv ω u v).mpr hp
      have hω' : ω ∈ (grid w h).edgeFinset.powerset ∧ Crosses ω := Finset.mem_filter.mp hω
      have he : s(u, v) ∈ (grid w h).edgeFinset :=
        (Finset.mem_powerset.mp hω'.1) hp.1
      have ha : (grid w h).Adj u v := by simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using he
      change Nat.dist u.1.val v.1.val + Nat.dist u.2.val v.2.val = 1 at ha
      simp only [radial, horizontal, if_pos hp, if_pos hp']
      by_cases hx : u.1.val = v.1.val
      · have hy : u.2.val ≠ v.2.val := by
          intro heq
          simp [hx, heq] at ha
        have hr : squaredRadius u < squaredRadius v ↔ u.2.val < v.2.val := by
          simp only [squaredRadius, hx, add_lt_add_iff_left,
            Nat.pow_lt_pow_iff_left two_ne_zero]
        have hr' : squaredRadius (ρ u) < squaredRadius (ρ v) ↔ v.2.val < u.2.val := by
          simp only [squaredRadius, hfst, hx, add_lt_add_iff_left,
            Nat.pow_lt_pow_iff_left two_ne_zero]
          exact Fin.rev_lt_rev
        rcases lt_or_gt_of_ne hy with hylt | hygt
        · norm_num [hr, hr', hx, hylt, not_lt_of_gt hylt]
        · norm_num [hr, hr', hx, hygt, not_lt_of_gt hygt]
      · have hdx : 0 < Nat.dist u.1.val v.1.val :=
          Nat.pos_of_ne_zero (fun hz => hx (Nat.eq_of_dist_eq_zero hz))
        have hdy : Nat.dist u.2.val v.2.val = 0 := by omega
        have hy : u.2 = v.2 := Fin.ext (Nat.eq_of_dist_eq_zero hdy)
        have hr : squaredRadius u < squaredRadius v ↔ u.1.val < v.1.val := by
          simp only [squaredRadius, hy, add_lt_add_iff_right,
            Nat.pow_lt_pow_iff_left two_ne_zero]
        have hr' : squaredRadius (ρ u) < squaredRadius (ρ v) ↔ u.1.val < v.1.val := by
          change u.1.val ^ 2 + u.2.rev.val ^ 2 < v.1.val ^ 2 + v.2.rev.val ^ 2 ↔ _
          simp only [hy, add_lt_add_iff_right, Nat.pow_lt_pow_iff_left two_ne_zero]
        rcases lt_or_gt_of_ne hx with hxlt | hxgt
        · norm_num [hr, hr', hxlt]
        · norm_num [hr, hr', hxgt, not_lt_of_gt hxgt]
    · have hp' : ¬OrientedPivotal (reflect ω) (ρ u) (ρ v) := fun h => hp ((hpiv ω u v).mp h)
      simp [radial, horizontal, hp, hp']

  have hpairSum (ω : Configuration w h) (hω : ω ∈ crossings) :
      signedCount ω + signedCount (reflect ω) =
        2 * ∑ u : Vertex w h, ∑ v : Vertex w h, horizontal ω u v := by
    have hperm :
        (∑ u : Vertex w h, ∑ v : Vertex w h, radial (reflect ω) (ρ u) (ρ v)) =
          signedCount (reflect ω) := by
      change _ = ∑ u : Vertex w h, ∑ v : Vertex w h, radial (reflect ω) u v
      calc
        _ = ∑ u : Vertex w h, ∑ v : Vertex w h, radial (reflect ω) (ρ u) v :=
          Finset.sum_congr rfl fun u _ => ρ.sum_comp (fun v => radial (reflect ω) (ρ u) v)
        _ = _ := ρ.sum_comp (fun u => ∑ v : Vertex w h, radial (reflect ω) u v)
    calc
      _ = ∑ u : Vertex w h, ∑ v : Vertex w h,
          (radial ω u v + radial (reflect ω) (ρ u) (ρ v)) := by
        change (∑ u : Vertex w h, ∑ v : Vertex w h, radial ω u v) +
          signedCount (reflect ω) = _
        simp only [Finset.sum_add_distrib, hperm]
      _ = _ := by
        simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => hpair ω hω u v
  have hperm :
      (∑ ω ∈ crossings, signedCount (reflect ω)) = ∑ ω ∈ crossings, signedCount ω :=
    Finset.sum_nbij' reflect reflect hclosed hclosed
      (fun ω _ => hreflectInv ω) (fun ω _ => hreflectInv ω) (fun _ _ => rfl)
  have hi :
      (∑ ω ∈ crossings, signedCount ω) =
        ∑ ω ∈ crossings, ∑ u : Vertex w h, ∑ v : Vertex w h, horizontal ω u v := by
    have hmain := Finset.sum_congr (s₂ := crossings) rfl hpairSum
    rw [Finset.sum_add_distrib, hperm, ← Finset.mul_sum] at hmain
    omega
  change (∑ ω ∈ crossings, (signedCount ω : ℝ)) / (crossings.card : ℝ) =
    (∑ ω ∈ crossings, ((∑ u : Vertex w h, ∑ v : Vertex w h, horizontal ω u v : ℤ) : ℝ)) /
      (crossings.card : ℝ)
  apply congrArg (fun x : ℝ => x / (crossings.card : ℝ))
  exact_mod_cast hi

/-- In squares, the horizontal signed mean diverges. -/
def H1 : Prop := by
  classical
  exact Tendsto (fun n : ℕ =>
    let crossings := (grid n n).edgeFinset.powerset.filter (fun ω => Crosses ω)
    (∑ ω ∈ crossings, ((∑ u : Vertex n n, ∑ v : Vertex n n,
      if OrientedPivotal ω u v then
        if u.1.val < v.1.val then (1 : ℤ)
        else if v.1.val < u.1.val then -1 else 0
      else 0 : ℤ) : ℝ)) / (crossings.card : ℝ)) atTop atTop

/-- In rectangles of each fixed aspect ratio greater than one, the horizontal
signed mean diverges. -/
def H2 : Prop := by
  classical
  exact ∀ a : ℝ, 1 < a → Tendsto (fun n : ℕ =>
    let w := ⌊a * (n : ℝ)⌋₊
    let crossings := (grid w n).edgeFinset.powerset.filter (fun ω => Crosses ω)
    (∑ ω ∈ crossings, ((∑ u : Vertex w n, ∑ v : Vertex w n,
      if OrientedPivotal ω u v then
        if u.1.val < v.1.val then (1 : ℤ)
        else if v.1.val < u.1.val then -1 else 0
      else 0 : ℤ) : ℝ)) / (crossings.card : ℝ)) atTop atTop

theorem main : H1 → H2 → type_of% @OMA.S_mo_109537.main := by
  intro hSquare hRectangle a ha
  have ht : Tendsto (fun n : ℕ => expectedSignedCount ⌊a * (n : ℝ)⌋₊ n) atTop atTop := by
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simpa only [one_mul, Nat.floor_natCast, horizontal_mean_eq, H1] using hSquare
    · simpa only [horizontal_mean_eq] using (show H2 from hRectangle) a ha'
  exact ⟨ht, (tendsto_atTop.1 ht (1 : ℝ)).mono (fun _ hn => zero_lt_one.trans_le hn)⟩

end OMA.R_mo_109537_R1
