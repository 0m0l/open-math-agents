import OMAStatements.S_mo_455953
import Mathlib

-- Problem: mo-455953
-- Upstream: https://mathoverflow.net/questions/455953
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)




namespace OMA.Aux_mo_455953
open OMA.S_mo_455953 Set TopologicalSpace
variable {G X : Type*} [Group G] [MetricSpace X] [MulAction G X]
  {o : X} {R : ℝ} {H K : Subgroup G} {b : Bool}

lemma near {x : X} (hx : dist x o ≤ R) {g : G}
    (hg : dist x (g • o) ≤ dist x o) : g ∈ moves o R := by
  change dist o (g • o) ≤ 2 * R
  linarith [dist_triangle o x (g • o), dist_comm o x]

lemma reg (a : agree (moves o R) H K) : region o R H ⊆ region o R K := by
  rintro x ⟨hx, h⟩
  refine ⟨hx, fun g hg => ?_⟩
  by_contra! e
  exact e.not_ge (h g ((a g (near hx e.le)).mpr hg))

lemma pairs (a : agree (moves o R) H K) :
    pairings b o R H ⊆ pairings b o R K := by
  rintro g ⟨hg, hn, x, hx, e, s⟩
  refine ⟨(a g (near hx.1 e.le)).mp hg, hn, x, reg a hx, e, ?_⟩
  intro hb k hk kn kg
  by_contra! f
  exact f.not_gt (s hb k ((a k (near hx.1 f)).mpr hk) kn kg)

lemma recover [IsIsometricSMul G X] (proper : (moves (G := G) o R).Finite)
    (free : Function.Injective (fun g : G => g • o))
    (mid : ∀ x y : X, ∃ m, dist m x = dist x y / 2 ∧ dist m y = dist x y / 2)
    (sharp : b = true → Sharp X)
    (eq : pairings b o R H = pairings b o R K) :
    ∀ g ∈ moves o R, g ∈ H → g ∈ K := by
  classical
  intro a ha ah
  by_contra ak
  let S := {g ∈ moves (G := G) o R | g ∈ H ∧ g ∉ K}
  have fin : S.Finite := proper.subset fun _ h => h.1
  obtain ⟨g, hg, least⟩ := fin.toFinset.exists_min_image (fun g => dist o (g • o))
    ⟨a, fin.mem_toFinset.mpr ⟨ha, ah, ak⟩⟩
  obtain ⟨gr, gh, gk⟩ := fin.mem_toFinset.mp hg
  change dist o (g • o) ≤ 2 * R at gr
  have small (h : G) (hh : h ∈ H) (d : dist o (h • o) < dist o (g • o)) : h ∈ K := by
    by_contra n
    exact d.not_ge (least h (fin.mem_toFinset.mpr ⟨d.le.trans gr, hh, n⟩))
  obtain ⟨m, mo, mg⟩ := mid o (g • o)
  have both (h : G) (hh : h ∈ H) (hm : dist m (h • o) ≤ dist m o) :
      dist o (h • o) = dist o (g • o) ∨ dist (g • o) (h • o) = dist o (g • o) := by
    by_contra! n
    have hk := small h hh (by
      apply lt_of_le_of_ne _ n.1
      linarith [dist_triangle o m (h • o), dist_comm o m])
    have fk := small (h⁻¹ * g) (H.mul_mem (H.inv_mem hh) gh) (by
      rw [← dist_smul h o, ← mul_smul, mul_inv_cancel_left, dist_comm]
      apply lt_of_le_of_ne _ n.2
      linarith [dist_triangle (g • o) m (h • o), dist_comm (g • o) m])
    exact gk (by simpa using K.mul_mem hk fk)
  apply gk
  suffices p : g ∈ pairings b o R H by
    rw [eq] at p
    exact p.1
  refine ⟨gh, fun e => gk (e.symm ▸ K.one_mem), m, ⟨by linarith, ?_⟩, by linarith, ?_⟩
  · intro h hh
    by_contra! d
    rcases both h hh d.le with e | e
    · linarith [dist_triangle o m (h • o), dist_comm o m]
    · linarith [dist_triangle (g • o) m (h • o), dist_comm (g • o) m]
  · intro hb h hh hn hg'
    by_contra! d
    rcases both h hh d with e | e
    · exact hg' (free (sharp hb o (g • o) m (h • o) mo mg (d.trans_eq mo) e))
    · rw [dist_comm o (g • o)] at mo mg e
      apply hn
      apply free
      simpa using sharp hb (g • o) o m (h • o) mg mo (d.trans_eq mo) e

end OMA.Aux_mo_455953

open OMA.S_mo_455953 OMA.Aux_mo_455953 Set TopologicalSpace

theorem OMA.solution : type_of% @OMA.S_mo_455953.main := by
  intro G _ X _ _ _ o proper free mid b sharp
  have key (R : ℝ) (H K : Subgroup G) :
      (agree (moves o R) H K ↔ pairings b o R H = pairings b o R K) ∧
      (agree (moves o R) H K → region o R H = region o R K) := by
    refine ⟨⟨fun a => Set.Subset.antisymm (pairs a) (pairs fun g hg => (a g hg).symm),
      fun e g hg => ⟨recover (proper R) free mid sharp e g hg,
        recover (proper R) free mid sharp e.symm g hg⟩⟩, ?_⟩
    exact fun a => Set.Subset.antisymm (reg a) (reg fun g hg => (a g hg).symm)
  have top : geometric G = polyhedral b o := by
    apply le_antisymm
    · apply le_generateFrom
      rintro _ ⟨H, R, rfl⟩
      apply isOpen_generateFrom_of_mem
      refine ⟨H, moves o R, proper R, ?_⟩
      ext K
      exact ⟨fun h => (key R H K).1.mpr h.2, fun a =>
        ⟨(key R H K).2 a, (key R H K).1.mp a⟩⟩
    · apply le_generateFrom
      rintro _ ⟨H, s, hs, rfl⟩
      obtain ⟨R, bound⟩ := (hs.image (fun g => dist o (g • o) / 2)).bddAbove
      apply (@isOpen_iff_forall_mem_open (Subgroup G) (polyhedral b o) _).mpr
      intro K hk
      refine ⟨{L | region o R K = region o R L ∧ pairings b o R K = pairings b o R L},
        ?_, isOpen_generateFrom_of_mem ⟨K, R, rfl⟩, rfl, rfl⟩
      intro L hl g hg
      apply (hk g hg).trans
      apply (key R K L).1.mpr hl.2 g
      change dist o (g • o) ≤ 2 * R
      have d : dist o (g • o) / 2 ≤ R := bound (mem_image_of_mem _ hg)
      linarith
  exact ⟨key, top, congrArg (@borel (Subgroup G)) top⟩
