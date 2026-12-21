import OMAStatements.S_mo_395976
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.List.Nodup

open OMA.S_mo_395976

namespace OMA.P_mo_395976

lemma sum_perm (A : AbGroupData) {xs ys : List A.Carrier} (h : xs.Perm ys) :
    listSum A xs = listSum A ys := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [listSum, ih]
  | swap x y l => simp only [listSum, ← A.add_assoc, A.add_comm y x]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

lemma norm_fixed (D : GaloisIntersectionData) (L : D.PicK.Carrier) (s : D.Γ.G) :
    D.actPic s (galoisNorm D L) = galoisNorm D L := by
  have zero_fixed : D.actPic s D.PicK.zero = D.PicK.zero := by
    let x := D.actPic s D.PicK.zero
    have h : D.PicK.add x x = x := by
      change D.PicK.add (D.actPic s D.PicK.zero) (D.actPic s D.PicK.zero) = _
      rw [← D.actPic_add, D.PicK.zero_add]
    calc
      x = D.PicK.add D.PicK.zero x := (D.PicK.zero_add x).symm
      _ = D.PicK.add (D.PicK.neg x) (D.PicK.add x x) := by
        rw [← D.PicK.add_assoc, D.PicK.add_left_neg]
      _ = D.PicK.zero := by rw [h, D.PicK.add_left_neg]
  have move (xs : List D.Γ.G) :
      D.actPic s (listSum D.PicK (xs.map (fun t => D.actPic t L))) =
        listSum D.PicK ((xs.map (D.Γ.mul s)).map (fun t => D.actPic t L)) := by
    induction xs with
    | nil => exact zero_fixed
    | cons t xs ih => simp only [List.map_cons, listSum, D.actPic_add, ih, D.actPic_mul]
  have cancel (t : D.Γ.G) : D.Γ.mul (D.Γ.inv s) (D.Γ.mul s t) = t := by
    rw [← D.Γ.mul_assoc, D.Γ.mul_left_inv, D.Γ.one_mul]
  have inj : Function.Injective (D.Γ.mul s) := by
    intro a b h
    simpa only [cancel] using congrArg (D.Γ.mul (D.Γ.inv s)) h
  have perm : (D.Γ.elems.map (D.Γ.mul s)).Perm D.Γ.elems := by
    apply (List.perm_ext_iff_of_nodup (List.Nodup.map inj D.Γ.elems_nodup) D.Γ.elems_nodup).mpr
    intro t
    refine ⟨fun _ => D.Γ.elems_complete t, fun _ => List.mem_map.mpr ⟨D.Γ.mul (D.Γ.inv s) t, D.Γ.elems_complete _, ?_⟩⟩
    rw [← D.Γ.mul_assoc, D.Γ.mul_right_inv, D.Γ.one_mul]
  exact (move D.Γ.elems).trans (sum_perm _ (perm.map _))

lemma num_iff (D : GaloisIntersectionData) (a b : D.PicK.Carrier) :
    NumEq D a b ↔ ∀ c, D.pair a c = D.pair b c := by
  simp only [NumEq, NumZero, D.pair_add_left, D.pair_neg_left]
  exact ⟨fun h c => by have hc := h c; omega, fun h c => by rw [h c]; omega⟩

lemma norm_num (D : GaloisIntersectionData) (L : D.PicK.Carrier)
    (h : ∀ s, NumEq D (D.actPic s L) L) :
    NumEq D (galoisNorm D L) (nsmul D.PicK D.Γ.elems.length L) := by
  apply (num_iff _ _ _).2
  intro c
  suffices step : ∀ xs : List D.Γ.G,
      D.pair (listSum D.PicK (xs.map (fun s => D.actPic s L))) c =
        D.pair (nsmul D.PicK xs.length L) c by exact step D.Γ.elems
  intro xs
  induction xs with
  | nil => rfl
  | cons s xs ih =>
    simp only [List.map_cons, listSum, List.length_cons, nsmul, D.pair_add_left, ih,
      (num_iff _ _ _).1 (h s) c]
    exact Int.add_comm _ _

end OMA.P_mo_395976

open OMA.P_mo_395976

theorem OMA.solution : type_of% @OMA.S_mo_395976.main := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro D
    have fixed (s : D.Γ.G) (L : D.PicK.Carrier) (h : NumZero D L) :
        NumZero D (D.actPic s L) := by
      intro c
      have hc := D.pair_galois s L (D.actCurve (D.Γ.inv s) c)
      rw [← D.actCurve_mul, D.Γ.mul_right_inv, D.actCurve_one] at hc
      exact hc.trans (h _)
    refine ⟨fixed, ?_, norm_fixed D, norm_num D, ?_⟩
    · intro s a b h
      have hh := fixed s _ h
      simpa only [NumEq, D.actPic_add, D.actPic_neg] using hh
    · intro PicX CurveX pullback curvePB pairX compat lift
      refine ⟨fun M h c => (compat M c).trans (h _), ?_⟩
      intro L h
      obtain ⟨M, e⟩ := lift _ (norm_fixed D L)
      exact ⟨M, e ▸ norm_num D L h⟩
  · intro s c
    change Int at c
    cases s <;> change (1 + -1) * c = 0 <;> simp
  · rintro ⟨⟨a, b⟩, h, hn⟩
    have hb := congrArg Prod.snd (h true)
    change a - b = b at hb
    have ha := hn (1 : Int)
    change (a + -1) * 1 = 0 at ha
    omega
  · intro A Pi IntPi fd stable
    refine ⟨?_, fun g x hx _ hg => fd.2.2 g x hx hg⟩
    rintro z hz ⟨g, w, hw, eq⟩
    have cancel (x : A.Cone) : A.actGCone (A.gInv g) (A.actGCone g x) = x := by
      rw [← A.actGCone_mul, A.gMul_left_inv, A.actGCone_one]
    have descended (s : A.Γ) : A.actGammaG s g = g ∧ A.actGammaCone s w = w := by
      have e : A.actGCone (A.actGammaG s g) (A.actGammaCone s w) = A.actGCone g w := by
        rw [← A.compat, eq, hz s]
      have back : A.actGCone (A.gMul (A.gInv g) (A.actGammaG s g)) (A.actGammaCone s w) = w := by
        rw [A.actGCone_mul, e, cancel]
      have hg := fd.2.2 _ _ (stable s w hw) (back.symm ▸ hw)
      have hg' : A.actGammaG s g = g := by
        have recover (k : A.G) : A.gMul (A.gInv (A.gInv g)) (A.gMul (A.gInv g) k) = k := by
          rw [← A.gMul_assoc, A.gMul_left_inv, A.gOne_mul]
        have hh := congrArg (A.gMul (A.gInv (A.gInv g))) (hg.trans (A.gMul_left_inv g).symm)
        exact (recover _).symm.trans (hh.trans (recover _))
      exact ⟨hg', by rw [hg'] at e; simpa only [cancel] using congrArg (A.actGCone (A.gInv g)) e⟩
    exact ⟨g, w, fun s => (descended s).1, hw, fun s => (descended s).2, eq⟩
  · refine ⟨fun _ h => h, ?_, ?_⟩
    · rintro ⟨u, v⟩
      let n := (u - v - 1) / 4
      refine ⟨n, (u - 2 * n, v + 2 * n), ?_, ?_⟩
      · change 1 ≤ (u - 2 * n) - (v + 2 * n) ∧ (u - 2 * n) - (v + 2 * n) ≤ 4
        dsimp [n]
        omega
      · apply Prod.ext <;> dsimp [nonInvCone] <;> omega
    · rintro g ⟨u, v⟩ h k
      change Int at g
      change 1 ≤ u - v ∧ u - v ≤ 4 at h
      change 1 ≤ (u + 2 * g) - (v - 2 * g) ∧ (u + 2 * g) - (v - 2 * g) ≤ 4 at k
      change g = (0 : Int)
      omega
  · exact ⟨((0 : Int), (0 : Int)), fun s => by cases s <;> rfl⟩
  · intro g h
    change Int at g
    have e := h true
    change -g = g at e
    change g = (0 : Int)
    omega
  · rintro ⟨⟨u, v⟩, h, k⟩
    have e := congrArg Prod.fst (k true)
    change v = u at e
    change 1 ≤ u - v ∧ u - v ≤ 4 at h
    omega
  · rintro ⟨n, b⟩
    cases b <;> simp [tildeAct] <;> split <;> simp_all
  · rintro ⟨n, b⟩ ⟨m, c⟩
    have parity (k : Int) : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases parity n with hn | hn <;> rcases parity m with hm | hm <;>
      have hnm : (n + m) % 2 = (n % 2 + m % 2) % 2 := by omega
    all_goals cases b <;> cases c <;> simp [tildeAct, tildeMul, hnm, hn, hm]
  · rintro s ⟨n, b⟩
    cases s <;> rfl
  · rintro ⟨b, e⟩
    cases b <;> simpa [tildeAct] using e
  · intro n
    refine ⟨n - n % 2, false, ?_, ?_⟩
    · have h : (n - n % 2) % 2 = 0 := by omega
      simp [tildeAct, h]
    · omega
