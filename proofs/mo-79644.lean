import OMAStatements.S_mo_79644

open OMA.S_mo_79644 Filter

private def cutRel {n : ℕ} (r : Fin n → Fin n → Prop) (a b : ℕ) : Prop :=
  ∃ (ha : a < n) (hb : b < n), r ⟨a, ha⟩ ⟨b, hb⟩

private theorem cut_iff {n a b : ℕ} (r : Fin n → Fin n → Prop) (ha : a < n) (hb : b < n) :
    cutRel r a b ↔ r ⟨a, ha⟩ ⟨b, hb⟩ := by simp [cutRel, ha, hb]

private theorem glueOrders (G : Subgroup (Equiv.Perm ℕ))
    (h : ∀ n, Window G n) : ∃ r : ℕ → ℕ → Prop, StrictOrder r ∧
      ∀ (g : G) x y, r x y ↔ r (g.val x) (g.val y) := by
  classical
  choose s hs hk using h
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have large (x : ℕ) : ∀ᶠ n in U, x < n := (eventually_gt_atTop x).filter_mono (Ultrafilter.of_le _)
  let r (a b : ℕ) := ∀ᶠ n in U, cutRel (s n) a b
  refine ⟨r, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨n, ha, hb, hn⟩ := hx.exists
    exact (hs n).1 _ hn
  · intro x y z hxy hyz
    filter_upwards [hxy, hyz] with n a b
    obtain ⟨hx, hy, H⟩ := a
    obtain ⟨_, hz, K⟩ := b
    exact ⟨hx, hz, (hs n).2.1 _ _ _ H K⟩
  · intro x y hne
    apply Ultrafilter.eventually_or.mp
    filter_upwards [large x, large y] with n hx hy
    rw [cut_iff _ hx hy, cut_iff _ hy hx]
    exact (hs n).2.2 _ _ (fun q => hne (congrArg Fin.val q))
  · intro g x y
    have ev : ∀ᶠ n in U, cutRel (s n) x y ↔ cutRel (s n) (g.val x) (g.val y) := by
      filter_upwards [large x, large y, large (g.val x), large (g.val y)] with n hx hy hx' hy'
      rw [cut_iff _ hx hy, cut_iff _ hx' hy']
      exact hk n g ⟨x,hx⟩ ⟨y,hy⟩ ⟨g.val x,hx'⟩ ⟨g.val y,hy'⟩ rfl rfl
    constructor
    · intro z
      filter_upwards [ev, z] with n he hn
      exact he.mp hn
    · intro z
      filter_upwards [ev, z] with n he hn
      exact he.mpr hn

theorem OMA.solution : type_of% @OMA.S_mo_79644.main := by
  intro G
  constructor
  · rintro ⟨r, ⟨irr, tr, tot⟩, inv⟩ n
    refine ⟨fun a b => r a.val b.val, ⟨fun a => irr _, fun a b c => tr _ _ _,
      fun x y h => tot _ _ (fun q => h (Fin.ext q))⟩, ?_⟩
    intro g a b c d ha hb
    simpa only [ha, hb] using inv g a.val b.val
  · exact glueOrders G
