import OMAStatements.S_mo_322983

open Filter OMA.S_mo_322983

namespace Mo322983

private lemma eventually_pair {U : Ultrafilter ℕ+}
    (hU : @Add.add _ Ultrafilter.add U U = U) (p : ℕ+ → Prop) :
    (∀ᶠ x in U, p x) ↔ ∀ᶠ x in U, ∀ᶠ y in U, p (x + y) := by
  have h := Ultrafilter.eventually_add U U p
  change (∀ᶠ x in ↑(@Add.add _ Ultrafilter.add U U), p x) ↔ _ at h
  rwa [hU] at h

private def multiples (m : ℕ) : Set ℕ+ := {x | m ∣ (x : ℕ)}

private lemma multiples_mem {U : Ultrafilter ℕ+}
    (hU : @Add.add _ Ultrafilter.add U U = U) (m : ℕ) [NeZero m] :
    multiples m ∈ U := by
  let f (x : ℕ+) : ZMod m := (x : ℕ)
  obtain ⟨r, hr⟩ := Ultrafilter.eq_pure_of_finite (U.map f)
  have he : ∀ᶠ x in U, f x = r := by
    change {z | z = r} ∈ U.map f
    rw [hr]
    simp
  have hadd (x y : ℕ+) : f (x + y) = f x + f y := by
    change (((x + y : ℕ+) : ℕ) : ZMod m) = _
    rw [PNat.add_coe, Nat.cast_add]
  have hs : ∀ᶠ x in U, f x = r + r := by
    apply (eventually_pair hU _).mpr
    filter_upwards [he] with x hx
    filter_upwards [he] with y hy
    rw [hadd, hx, hy]
  obtain ⟨x, hx, hy⟩ := (he.and hs).exists
  have hr0 : r = 0 := by
    apply add_left_cancel (a := r)
    simpa only [add_zero] using hy.symm.trans hx
  filter_upwards [he] with x hx
  exact (ZMod.natCast_eq_zero_iff _ _).mp (hx.trans hr0)

private lemma fs_tail_subset (s : Stream' ℕ+) (B : ℕ → Set ℕ+)
    (hh : ∀ n, s.get n ∈ B n)
    (hn : ∀ n, B (n + 1) ⊆ B n)
    (ha : ∀ n, ∀ x ∈ B (n + 1), s.get n + x ∈ B n) :
    ∀ n, Hindman.FS (s.drop n) ⊆ B n := by
  have aux {r : Stream' ℕ+} {x : ℕ+} (hx : x ∈ Hindman.FS r) :
      ∀ n, r = s.drop n → x ∈ B n := by
    induction hx with
    | head' r =>
      intro n h
      simpa only [h, Stream'.head_drop] using hh n
    | tail' r x hx ih =>
      intro n h
      exact hn n (ih (n + 1) (by simp only [h, Stream'.tail_drop']))
    | cons' r x hx ih =>
      intro n h
      rw [h, Stream'.head_drop]
      exact ha n x (ih (n + 1) (by simp only [h, Stream'.tail_drop']))
  exact fun n _ hx => aux hx n rfl

private lemma fs_tail_mem {V : Ultrafilter ℕ+}
    (hV : @Add.add _ Ultrafilter.add V V = V) {s : Stream' ℕ+}
    (hs : Hindman.FS s ∈ V)
    (ht : Hindman.FS s.tail ⊆ multiples ((s.head : ℕ) + 1)) :
    Hindman.FS s.tail ∈ V := by
  have hm := multiples_mem hV ((s.head : ℕ) + 1)
  have hnd : ¬ ((s.head : ℕ) + 1) ∣ (s.head : ℕ) := by
    intro hd
    have := Nat.le_of_dvd s.head.pos hd
    omega
  apply Filter.mem_of_superset (Filter.inter_mem hs hm)
  rintro x ⟨hx, hd⟩
  change _ ∣ (x : ℕ) at hd
  cases hx with
  | head' => exact (hnd hd).elim
  | tail' _ _ hy => exact hy
  | cons' _ y hy =>
    rw [PNat.add_coe] at hd
    exact (hnd ((Nat.dvd_add_iff_left (ht hy)).mpr hd)).elim

private lemma diagonal {U : Ultrafilter ℕ+}
    (hU : @Add.add _ Ultrafilter.add U U = U)
    (C : ℕ → Set ℕ+) (hC : ∀ n, C n ∈ U) :
    ∃ s : Stream' ℕ+, ∀ V : Ultrafilter ℕ+,
      @Add.add _ Ultrafilter.add V V = V →
      Hindman.FS s ∈ V → ∀ n, C n ∈ V := by
  classical
  let Large := {S : Set ℕ+ // S ∈ U}
  have select (S : Large) :
      ∃ x ∈ S.val, {y : ℕ+ | x + y ∈ S.val} ∈ U :=
    ((show ∀ᶠ x in U, x ∈ S.val from S.property).and
      ((eventually_pair hU (· ∈ S.val)).mp S.property)).exists
  let pick (S : Large) := (select S).choose
  have hp (S : Large) :
      pick S ∈ S.val ∧ {y : ℕ+ | pick S + y ∈ S.val} ∈ U :=
    (select S).choose_spec
  let next (n : ℕ) (S : Large) : Large :=
    ⟨(S.val ∩ {y | pick S + y ∈ S.val}) ∩
        (C (n + 1) ∩ multiples ((pick S : ℕ) + 1)),
      Filter.inter_mem (Filter.inter_mem S.property (hp S).2)
        (Filter.inter_mem (hC (n + 1)) (multiples_mem hU _))⟩
  let D : ℕ → Large := Nat.rec ⟨C 0, hC 0⟩ next
  let s : Stream' ℕ+ := fun n => pick (D n)
  have hfs := fs_tail_subset s (fun n => (D n).val)
    (fun n => (hp (D n)).1)
    (fun n _ hx => hx.1.1)
    (fun n _ hx => hx.1.2)
  refine ⟨s, ?_⟩
  intro V hV hs
  have htail : ∀ n, Hindman.FS (s.drop n) ∈ V := by
    intro n
    induction n with
    | zero => simpa only [Stream'.drop_zero] using hs
    | succ n ih =>
      rw [← Stream'.tail_drop']
      apply fs_tail_mem hV ih
      rw [Stream'.tail_drop', Stream'.head_drop]
      exact fun _ hx => (hfs (n + 1) hx).2.2
  intro n
  apply Filter.mem_of_superset (htail n)
  intro x hx
  have hx' := hfs n hx
  cases n with
  | zero => exact hx'
  | succ n => exact hx'.2.1

end Mo322983

theorem OMA.solution : type_of% @OMA.S_mo_322983.main := by
  intro A
  constructor
  · intro h s
    obtain ⟨U, hU, hs⟩ := Hindman.exists_idempotent_ultrafilter_le_FS s
    obtain ⟨a, b, hab⟩ := h U hU
    obtain ⟨t, ht⟩ := Hindman.exists_FS_of_large U hU
      (Hindman.FS s ∩ affinePreimage A a b) (Filter.inter_mem hs hab)
    exact ⟨t, a, b, ht⟩
  · intro h U hU
    by_contra! hnone
    let e : ℕ → ℕ+ × ℤ := fun n => (Encodable.decode n).getD (1, 0)
    have he : Function.Surjective e := Encodable.surjective_decode_getD _ (1, 0)
    let C (n : ℕ) := (affinePreimage A (e n).1 (e n).2)ᶜ
    have hC (n : ℕ) : C n ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr (hnone _ _)
    obtain ⟨s, hs⟩ := Mo322983.diagonal hU C hC
    obtain ⟨t, a, b, ht⟩ := h s
    obtain ⟨V, hV, htV⟩ := Hindman.exists_idempotent_ultrafilter_le_FS t
    have hsV : Hindman.FS s ∈ V := Filter.mem_of_superset htV (fun _ hx => (ht hx).1)
    have habV : affinePreimage A a b ∈ V :=
      Filter.mem_of_superset htV (fun _ hx => (ht hx).2)
    obtain ⟨n, hn⟩ := he (a, b)
    have hcV : (affinePreimage A a b)ᶜ ∈ V := by
      simpa only [C, hn] using hs V hV hsV n
    exact (Ultrafilter.compl_mem_iff_notMem.mp hcV) habV
