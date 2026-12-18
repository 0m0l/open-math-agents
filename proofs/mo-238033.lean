import OMAStatements.S_mo_238033
import Mathlib

namespace OMA.P_mo_238033
open OMA.S_mo_238033

/-! Part 1: the disk algebra -/
section disk
variable {k : Type} [CommRing k] (m : Nat)

theorem mul_nil (f g : List Bool → k) : diskMul f g [] = f [] * g [] := by
  simp [diskMul, splits, sumList]

theorem mul_cons (f g : List Bool → k) (x : Bool) (xs : List Bool) :
    diskMul f g (x :: xs) = f [] * g (x :: xs) + diskMul (fun u => f (x :: u)) g xs := by
  unfold diskMul
  simp only [splits, List.map_cons, List.map_map, sumList]
  rfl

theorem mul_add_left (F G h : List Bool → k) (w : List Bool) :
    diskMul (fun u => F u + G u) h w = diskMul F h w + diskMul G h w := by
  induction w generalizing F G with
  | nil => simp only [mul_nil]; ring
  | cons x xs ih =>
    rw [mul_cons, mul_cons, mul_cons, ih (fun u => F (x :: u)) (fun u => G (x :: u))]; ring

theorem mul_smul_left (a : k) (F h : List Bool → k) (w : List Bool) :
    diskMul (fun u => a * F u) h w = a * diskMul F h w := by
  induction w generalizing F with
  | nil => simp only [mul_nil]; ring
  | cons x xs ih => rw [mul_cons, mul_cons, ih (fun u => F (x :: u))]; ring

theorem mul_zero_left (h : List Bool → k) (w : List Bool) :
    diskMul (fun _ => (0 : k)) h w = 0 := by
  induction w with
  | nil => simp [mul_nil]
  | cons x xs ih => rw [mul_cons, ih]; ring

theorem mul_assoc' (f g h : List Bool → k) (w : List Bool) :
    diskMul (diskMul f g) h w = diskMul f (diskMul g h) w := by
  induction w generalizing f with
  | nil => simp only [mul_nil]; ring
  | cons x xs ih =>
    have e : (fun u => diskMul f g (x :: u)) =
        fun u => f [] * g (x :: u) + diskMul (fun v => f (x :: v)) g u := by
      funext u; rw [mul_cons]
    rw [mul_cons, e, mul_add_left, mul_smul_left, mul_cons f, mul_cons g, ih, mul_nil]
    ring

theorem one_mul' (f : List Bool → k) (w : List Bool) : diskMul diskOne f w = f w := by
  cases w with
  | nil => simp [mul_nil, diskOne]
  | cons x xs =>
    rw [mul_cons]
    have : (fun u => (diskOne (x :: u) : k)) = fun _ => 0 := by funext u; rfl
    rw [this, mul_zero_left]; simp [diskOne]

theorem mul_one' (f : List Bool → k) (w : List Bool) : diskMul f diskOne w = f w := by
  induction w generalizing f with
  | nil => simp [mul_nil, diskOne]
  | cons x xs ih => rw [mul_cons, ih]; simp [diskOne]

theorem D_add (F G : List Bool → k) (w : List Bool) :
    diskDiff m (fun u => F u + G u) w = diskDiff m F w + diskDiff m G w := by
  induction w generalizing F G with
  | nil => simp [diskDiff]
  | cons x xs ih =>
    cases x
    · simp only [diskDiff]; rw [ih (fun u => F (false :: u)) (fun u => G (false :: u))]; ring
    · simp only [diskDiff]; rw [ih (fun u => F (true :: u)) (fun u => G (true :: u))]; ring

theorem D_smul (a : k) (F : List Bool → k) (w : List Bool) :
    diskDiff m (fun u => a * F u) w = a * diskDiff m F w := by
  induction w generalizing F with
  | nil => simp [diskDiff]
  | cons x xs ih =>
    cases x
    · simp only [diskDiff]; rw [ih (fun u => F (false :: u))]; ring
    · simp only [diskDiff]; rw [ih (fun u => F (true :: u))]; ring

theorem D_zero (w : List Bool) : diskDiff m (fun _ => (0 : k)) w = 0 := by
  induction w with
  | nil => simp [diskDiff]
  | cons x xs ih => cases x <;> simp [diskDiff, ih]

theorem ks_add (a b : Nat) : koszulSign k (a + b) = koszulSign k a * koszulSign k b := by
  unfold koszulSign
  rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;>
  simp [Nat.add_mod, ha, hb]

theorem ks_succ : koszulSign k (m + 1) + koszulSign k m = 0 := by
  unfold koszulSign
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · have : (m + 1) % 2 = 1 := by omega
    simp [h, this]
  · have : (m + 1) % 2 = 0 := by omega
    simp [h, this]

theorem ks_cons (x : Bool) (u : List Bool) :
    koszulSign k (wordDeg m (x :: u)) = koszulSign k (genDeg m x) * koszulSign k (wordDeg m u) := by
  simp only [wordDeg]; exact ks_add _ _

theorem ks_nil : koszulSign k (wordDeg m []) = 1 := by simp [wordDeg, koszulSign]

theorem D_sq (f : List Bool → k) (w : List Bool) : diskDiff m (diskDiff m f) w = 0 := by
  induction w generalizing f with
  | nil => simp [diskDiff]
  | cons x xs ih =>
    cases x
    · simp only [diskDiff]
      rw [D_smul, ih]; ring
    · simp only [diskDiff]
      rw [D_add, D_smul, ih]
      linear_combination (diskDiff m (fun u => f (false :: u)) xs) * ks_succ (k := k) m

theorem leibniz (f g : List Bool → k) (w : List Bool) :
    diskDiff m (diskMul f g) w =
      diskMul (diskDiff m f) g w +
      diskMul (fun u => koszulSign k (wordDeg m u) * f u) (diskDiff m g) w := by
  induction w generalizing f with
  | nil => simp [diskDiff, mul_nil]
  | cons x xs ih =>
    cases x
    · have e1 : (fun u => koszulSign k (m + 1) * koszulSign k (wordDeg m u) * f (false :: u)) =
          fun u => koszulSign k (m + 1) * (koszulSign k (wordDeg m u) * f (false :: u)) := by
        funext u; ring
      simp only [diskDiff, mul_cons, ks_cons, ks_nil, genDeg]
      rw [D_add, D_smul, ih, e1]
      simp only [mul_add_left, mul_smul_left]
      ring
    · have e1 : (fun u => koszulSign k m * koszulSign k (wordDeg m u) * f (true :: u)) =
          fun u => koszulSign k m * (koszulSign k (wordDeg m u) * f (true :: u)) := by
        funext u; ring
      simp only [diskDiff, mul_cons, ks_cons, ks_nil, genDeg]
      rw [D_add, D_smul, ih, e1]
      simp only [mul_add_left, mul_smul_left]
      ring

theorem homotopy (f : List Bool → k) (w : List Bool) :
    diskDiff m (diskHomotopy f) w + diskHomotopy (diskDiff m f) w =
      if w = [] then 0 else f w := by
  match w with
  | [] => simp [diskDiff, diskHomotopy]
  | false :: w' =>
    simp only [diskDiff, diskHomotopy]
    simp
    linear_combination (diskDiff m (fun u => f (true :: u)) w') * ks_succ (k := k) m
  | true :: w' =>
    simp only [diskDiff, diskHomotopy]
    simp [D_zero]

end disk

/-! Homological parts -/

section
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

theorem mz (f : X → Y) (h : ∀ x y, f (x + y) = f x + f y) : f 0 = 0 := by
  have h1 := h 0 0
  rw [add_zero] at h1
  have h2 : f 0 - f 0 = f 0 + f 0 - f 0 := congrArg (· - f 0) h1
  rw [sub_self, add_sub_cancel_right] at h2
  exact h2.symm

theorem ms (f : X → Y) (h : ∀ x y, f (x + y) = f x + f y) (x y : X) : f (x - y) = f x - f y := by
  have h1 := h (x - y) y
  rw [sub_add_cancel] at h1
  rw [h1, add_sub_cancel_right]
end

end OMA.P_mo_238033

open OMA.P_mo_238033 OMA.S_mo_238033 in
/-- Disk algebra identities by induction on words; lifting properties, 2-out-of-3 and retracts
by elementwise cocycle/coboundary chasing; flatness statements are direct injectivity arguments. -/
theorem OMA.solution : type_of% @OMA.S_mo_238033.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k _ m
    refine ⟨fun f g h w => mul_assoc' f g h w, fun f w => ⟨one_mul' f w, mul_one' f w⟩,
      fun f w => D_sq m f w, fun f g w => leibniz m f g w, fun f w => homotopy m f w, ?_⟩
    intro f hd h0 w
    have := homotopy m f w
    have h2 : diskHomotopy (diskDiff m f) w = 0 := by
      match w with
      | [] => rfl
      | false :: w' => exact hd _
      | true :: w' => rfl
    rw [h2, add_zero] at this
    rw [this]
    split
    · rename_i hw; subst hw; exact h0.symm
    · rfl
  · intro k _ A B _ _ _ _ dA dB f hA hB hf
    constructor
    · intro h n y
      obtain ⟨xe, xb, -, -, hx, -⟩ := h n y (dB n y) rfl (by
        cases n with
        | zero => trivial
        | succ n => exact hB.2.2 n y)
      exact ⟨xe, hx⟩
    · intro hfib m ye yb hye _
      obtain ⟨xe, hxe⟩ := hfib m ye
      refine ⟨xe, dA m xe, rfl, ?_, hxe, ?_⟩
      · cases m with
        | zero => trivial
        | succ m => exact hA.2.2 m xe
      · rw [← hye, ← hxe]; exact hf.2.2 m xe
  · intro k _ A B _ _ _ _ dA dB f hA hB hf
    have fz : ∀ n, f n 0 = 0 := fun n => mz (f n) (hf.1 n)
    have dAz : ∀ n, dA n 0 = 0 := fun n => mz (dA n) (hA.1 n)
    have dBz : ∀ n, dB n 0 = 0 := fun n => mz (dB n) (hB.1 n)
    constructor
    · rintro ⟨ha, hb⟩
      have cyc : ∀ n (y : B n), IsCocycle dB n y → ∃ x, IsCocycle dA n x ∧ f n x = y := by
        intro n y hy
        cases n with
        | zero => obtain ⟨x, hx⟩ := ha y; exact ⟨x, trivial, hx⟩
        | succ n =>
          have hz : IsCocycle dA n (0 : A n) := by
            cases n with
            | zero => trivial
            | succ n => exact dAz n
          obtain ⟨x, hx1, hx2⟩ := hb n 0 y hz (by rw [fz]; exact hy)
          exact ⟨x, hx1, hx2⟩
      refine ⟨fun n y => ?_, fun n x hx ⟨y, hy⟩ => ?_, fun n y hy => ?_⟩
      · obtain ⟨z, hz, hfz⟩ := cyc n (dB n y) (by
          cases n with
          | zero => trivial
          | succ n => exact hB.2.2 n y)
        obtain ⟨x, -, hx⟩ := hb n z y hz hfz.symm
        exact ⟨x, hx⟩
      · obtain ⟨x', hx', -⟩ := hb n x y hx hy
        exact ⟨x', hx'⟩
      · obtain ⟨x, hx, hfx⟩ := cyc n y hy
        exact ⟨x, hx, 0, by rw [dBz, add_zero, hfx]⟩
    · rintro ⟨hfib, hinj, hsurj⟩
      refine ⟨fun y => ?_, fun m z y hz hy => ?_⟩
      · obtain ⟨x, -, w, hw⟩ := hsurj 0 y trivial
        obtain ⟨x', hx'⟩ := hfib 0 w
        refine ⟨x + dA 0 x', ?_⟩
        rw [hf.1, hf.2.2, hx', hw]
      · obtain ⟨x0, hx0⟩ := hinj m z hz ⟨y, hy⟩
        have hcyc : IsCocycle dB (m + 1) (y - f (m + 1) x0) := by
          show dB m (y - f (m + 1) x0) = 0
          rw [ms (dB m) (hB.1 m), ← hf.2.2, hx0, hy, sub_self]
        obtain ⟨x1, hx1, w, hw⟩ := hsurj (m + 1) _ hcyc
        obtain ⟨x2, hx2⟩ := hfib (m + 1) w
        refine ⟨x0 + x1 + dA (m + 1) x2, ?_, ?_⟩
        · rw [hA.1, hA.1, hA.2.2, hx0]
          have : dA m x1 = 0 := hx1
          rw [this]; simp
        · rw [hf.1, hf.1, hf.2.2, hx2, add_assoc, ← hw]; abel
  · intro k _ A B C _ _ _ _ _ _ dA dB dC f g hB hC hf hg
    have fz : ∀ n, f n 0 = 0 := fun n => mz (f n) (hf.1 n)
    have gz : ∀ n, g n 0 = 0 := fun n => mz (g n) (hg.1 n)
    have cycf : ∀ n (x : A n), IsCocycle dA n x → IsCocycle dB n (f n x) := by
      intro n x hx
      cases n with
      | zero => trivial
      | succ n => show dB n (f (n + 1) x) = 0; rw [← hf.2.2]; rw [show dA n x = 0 from hx, fz]
    have cycg : ∀ n (y : B n), IsCocycle dB n y → IsCocycle dC n (g n y) := by
      intro n y hy
      cases n with
      | zero => trivial
      | succ n => show dC n (g (n + 1) y) = 0; rw [← hg.2.2]; rw [show dB n y = 0 from hy, gz]
    refine ⟨fun ⟨fi, fs⟩ ⟨gi, gs⟩ => ⟨fun n x hx hc => ?_, fun n z hz => ?_⟩,
      fun ⟨fi, fs⟩ ⟨ci, cs⟩ => ⟨fun n y hy hc => ?_, fun n z hz => ?_⟩,
      fun ⟨gi, gs⟩ ⟨ci, cs⟩ => ⟨fun n x hx hc => ?_, fun n y hy => ?_⟩⟩
    · exact fi n x hx (gi n (f n x) (cycf n x hx) hc)
    · obtain ⟨y, hy, w, hw⟩ := gs n z hz
      obtain ⟨x, hx, v, hv⟩ := fs n y hy
      refine ⟨x, hx, g (n + 1) v + w, ?_⟩
      rw [hw, hv, hg.1, hg.2.2, hC.1]; abel
    · obtain ⟨w, hw⟩ := hc
      obtain ⟨x, hx, v, hv⟩ := fs n y hy
      have hgx : IsCoboundary dC n (g n (f n x)) := by
        refine ⟨w - g (n + 1) v, ?_⟩
        rw [ms (dC n) (hC.1 n), hw, hv, hg.1, ← hg.2.2]; abel
      obtain ⟨u, hu⟩ := ci n x hx hgx
      refine ⟨f (n + 1) u + v, ?_⟩
      rw [hB.1, ← hf.2.2, hu, hv]
    · obtain ⟨x, hx, w, hw⟩ := cs n z hz
      exact ⟨f n x, cycf n x hx, w, hw⟩
    · obtain ⟨w, hw⟩ := hc
      exact ci n x hx ⟨g (n + 1) w, by rw [← hg.2.2, hw]⟩
    · obtain ⟨x, hx, w, hw⟩ := cs n (g n y) (cycg n y hy)
      have hcy : IsCocycle dB n (y - f n x) := by
        cases n with
        | zero => trivial
        | succ n =>
          show dB n (y - f (n + 1) x) = 0
          rw [ms (dB n) (hB.1 n), ← hf.2.2, show dA n x = 0 from hx, fz,
            show dB n y = 0 from hy, sub_zero]
      obtain ⟨v, hv⟩ := gi n (y - f n x) hcy ⟨w, by rw [ms (g n) (hg.1 n), hw]; abel⟩
      exact ⟨x, hx, v, by rw [hv]; abel⟩
  · intro k _ A B A' B' _ _ _ _ _ _ _ _ dA dB dA' dB' f g iA rA iB rB hiA hrA hiB hrB hret
    obtain ⟨hrAiA, hrBiB, hfi, hrf⟩ := hret
    have iAz : ∀ n, iA n 0 = 0 := fun n => mz (iA n) (hiA.1 n)
    have iBz : ∀ n, iB n 0 = 0 := fun n => mz (iB n) (hiB.1 n)
    constructor
    · rintro ⟨fi, fs⟩
      refine ⟨fun n x hx ⟨y, hy⟩ => ?_, fun n y hy => ?_⟩
      · have hcx : IsCocycle dA n (iA n x) := by
          cases n with
          | zero => trivial
          | succ n =>
            show dA n (iA (n + 1) x) = 0
            rw [← hiA.2.2, show dA' n x = 0 from hx, iAz]
        obtain ⟨u, hu⟩ := fi n (iA n x) hcx ⟨iB (n + 1) y, by rw [← hiB.2.2, hy, hfi]⟩
        refine ⟨rA (n + 1) u, ?_⟩
        rw [← hrA.2.2, hu, hrAiA]
      · have hcy : IsCocycle dB n (iB n y) := by
          cases n with
          | zero => trivial
          | succ n =>
            show dB n (iB (n + 1) y) = 0
            rw [← hiB.2.2, show dB' n y = 0 from hy, iBz]
        obtain ⟨x, hx, w, hw⟩ := fs n (iB n y) hcy
        refine ⟨rA n x, ?_, rB (n + 1) w, ?_⟩
        · cases n with
          | zero => trivial
          | succ n =>
            show dA' n (rA (n + 1) x) = 0
            rw [← hrA.2.2, show dA n x = 0 from hx]
            exact mz (rA n) (hrA.1 n)
        · rw [← hrf, ← hrB.2.2, ← hrB.1, ← hw, hrBiB]
    · intro hfib n y
      obtain ⟨x, hx⟩ := hfib n (iB (n + 1) y)
      exact ⟨rA (n + 1) x, by rw [← hrf, hx, hrBiB]⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro I N₁ N₂ ι hι u v h
      funext i
      exact hι _ _ (congrFun h i)
    · intro F G mapF mapG hF hG N₁ N₂ ι hι u v h
      exact hF _ _ (mapG ι) (hG _ _ ι hι) u v h
    · intro F G mapF mapG inc ret hret hnat hG N₁ N₂ ι hι u v h
      have h1 : mapG ι (inc N₁ u) = mapG ι (inc N₁ v) := by simp only [hnat, h]
      have h2 := hG _ _ ι hι _ _ h1
      rw [← hret N₁ u, ← hret N₁ v, h2]
