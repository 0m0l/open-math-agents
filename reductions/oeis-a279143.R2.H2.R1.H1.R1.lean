import OMAReductions.R_oeis_a279143_R2_H2_R1

/-!
# Rule 137 on a chain of oscillating cells

Two light conditions at odd times protect the north and east neighbours
of (8,4). The intervening dark cells are then protected by alternating
pairs, down to (6,2). In particular light at every odd time at (9,5)
would suffice for both conditions. This also supplies the sibling H2.
Neither the cross at (7,0) nor any assumption on (9,1) is needed.

The finite cone check adapts the start lemma of @jq-Qin in PR #272831,
with the larger radius 31. The reflection lemma is from the R2 reduction.
-/

namespace OMA.R_oeis_a279143_R2_H2_R1_H1_R1

open OMA.S_oeis_a279143
open OMA.R_oeis_a279143_R2 (mirrorX)
open OMA.R_oeis_a279143_R2_H2_R1 (update staysDark swap reflect)

def H1 : Prop := ∀ t : ℕ, 18 ≤ t → t % 2 = 1 →
    cell 137 t 9 5 = true ∨ cell 137 t 7 5 = true ∨ cell 137 t 8 6 = true

def H2 : Prop := ∀ t : ℕ, 18 ≤ t → t % 2 = 1 →
    cell 137 t 10 4 = true ∨ cell 137 t 9 5 = true ∨ cell 137 t 9 3 = true

lemma guards (h : ∀ t : ℕ, 18 ≤ t → t % 2 = 1 → cell 137 t 9 5 = true) : H1 ∧ H2 :=
  ⟨fun t ht hr => Or.inl (h t ht hr), fun t ht hr => Or.inr (Or.inl (h t ht hr))⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4800000 in
lemma initial :
    cell 137 18 1 0 = false ∧
    cell 137 18 2 0 = decide (18 % 2 = 0) ∧
    cell 137 18 3 0 = false ∧
    cell 137 18 4 0 = decide (18 % 2 = 0) ∧
    cell 137 18 5 0 = false ∧
    cell 137 18 1 1 = decide (18 % 2 = 1) ∧
    cell 137 18 2 1 = false ∧
    cell 137 18 3 1 = decide (18 % 2 = 1) ∧
    cell 137 18 4 1 = false ∧
    cell 137 18 5 1 = decide (18 % 2 = 1) ∧
    cell 137 18 6 1 = false ∧
    cell 137 18 3 2 = false ∧
    cell 137 18 4 2 = decide (18 % 2 = 0) ∧
    cell 137 18 5 2 = false ∧
    cell 137 18 6 2 = decide (18 % 2 = 0) ∧
    cell 137 18 7 2 = false ∧
    cell 137 18 3 3 = decide (18 % 2 = 1) ∧
    cell 137 18 4 3 = false ∧
    cell 137 18 6 3 = false ∧
    cell 137 18 7 3 = decide (18 % 2 = 1) ∧
    cell 137 18 8 3 = false ∧
    cell 137 18 7 4 = false ∧
    cell 137 18 8 4 = decide (18 % 2 = 0) ∧
    cell 137 18 9 4 = false ∧
    cell 137 18 8 5 = false := by
  let slices : List ℕ := [
    1,
    9745314018207022285701452024531140379965793248139193213380349381391088607147462905083437579148884423455438385383423616824481140262781137799613014000039769526576760966645716638239262824675715610036236212446904751278236580025773281687713499980973897411285782269769388177782477067409747345404,
    18446744073709551621,
    528294531504674713722220738149403894540775681814333601529306974218510304814735669867472839849463908378263218747261632846365784407109534020065809921918522497524684962771355104223543480824874991909401829371799609378909818323622983338059151116258425839700468333278595645424,
    340282366920938463481821351505477763093,
    28638903938479004513925973407441463212257173985387246214676873035679614517869956558379859477308620908966733917703922270099841448091510205191141252949102842611459060981693528989317175686593163435407506598993631235981059751114810516045713155552878526400,
    6277101735386680765537201257970815058761351806097385586773,
    1552518093385130295882070228558311182255330188956273386819994176905372548913996069793898664502207479865704469829553546305865664120641502485674283464306868737123289922711803140884698209016778952744124470358019087664991008729233096448,
    115792089237316195429848086744074588618807185923690607260733200151604059177309,
    84162174483560575875681031708745769788283568749321413255759547677134650978049384246088236136314863603333337256247236594326573336723728696716347343378093682485940400091416804484530424564648733760329746998771055636,
    2135987035920910082973982152410052985061137828724813020152627711388588255097982983287524816848193,
    4562440620809023177273087009013343751599493669888163029512022821257522386714863926894268799532165591932042541585892266041700927765840715962167293446689364010330147048725445478412022587548758044,
    39402006196394479214415027136064523889906394850699518726478826039845755055531973434118252529812456274954478180898261,
    247330401645862823864815917675996276704563111403629184544663422712118015230178546805465079229550812483789206713027660544737060800086668934321346820993482332251860484105945408,
    726838724295606890746333838888324919379268912895556753771025788697399045717118192130129129853631384725873114670869820212010229474284565,
    13407807936186094203113364359843771429996462176467782435132086252133283592899426390388666525515111405373405859319341744657890725368986785583242030165852608,
    726838724295606890746333838897498913843229198942000037352349928550739260056004720092795497414576355723003899426878811716764198972185941,
    338460656060009288951515061575340608153233187744783055543865539172314956165876898901024309638257840252372702193825017141138432,
    3978585893709927012170296222551648935441325318171284635134930967789942331931623088456149]
  let b (t : ℕ) (x y : ℤ) : Bool :=
    (slices.getD t 0).testBit (x.natAbs + 32*y.natAbs)
  have init : ∀ x : ℕ, x < 32 → ∀ y : ℕ, y < 32-x →
      decide ((x : ℤ) = 0 ∧ (y : ℤ) = 0) = b 0 x y := by
    unfold b slices
    decide +kernel
  have step : ∀ t : ℕ, t < 18 → ∀ x : ℕ, x < 31-t → ∀ y : ℕ, y < 31-t-x →
      (137:ℕ).testBit ((b t x y).toNat + 2 * ((b t (x+1) y).toNat +
        (b t ((x:ℤ)-1) y).toNat + (b t x (y+1)).toNat + (b t x ((y:ℤ)-1)).toNat)) =
      b (t+1) x y := by
    unfold b slices
    decide +kernel
  have grid (t : ℕ) (ht : t ≤ 18) (x y : ℕ) (hxy : x+y+t ≤ 31) :
      cell 137 t x y = b t x y := by
    induction t generalizing x y with
    | zero => exact init x (by omega) y (by omega)
    | succ t ih =>
      have prev (i j : ℤ) (h : i.natAbs + j.natAbs + t ≤ 31) :
          cell 137 t i j = b t i j := by
        have hc := ih (by omega) i.natAbs j.natAbs h
        simp only [b, Int.natAbs_natCast] at hc
        rw [Int.natCast_natAbs, Int.natCast_natAbs] at hc
        have refl (a k : ℤ) : cell 137 t |a| k = cell 137 t a k := by
          rcases le_total 0 a with ha | ha
          · rw [abs_of_nonneg ha]
          rw [abs_of_nonpos ha, mirrorX]
        rw [refl, swap, refl, swap] at hc
        exact hc
      exact update t x y (prev _ _ (by omega)) (prev _ _ (by omega)) (prev _ _ (by omega))
        (prev _ _ (by omega)) (prev _ _ (by omega)) (step t (by omega) x (by omega) y (by omega))
  refine ⟨(grid 18 (by decide) 1 0 (by decide)).trans ?_,
    (grid 18 (by decide) 2 0 (by decide)).trans ?_,
    (grid 18 (by decide) 3 0 (by decide)).trans ?_,
    (grid 18 (by decide) 4 0 (by decide)).trans ?_,
    (grid 18 (by decide) 5 0 (by decide)).trans ?_,
    (grid 18 (by decide) 1 1 (by decide)).trans ?_,
    (grid 18 (by decide) 2 1 (by decide)).trans ?_,
    (grid 18 (by decide) 3 1 (by decide)).trans ?_,
    (grid 18 (by decide) 4 1 (by decide)).trans ?_,
    (grid 18 (by decide) 5 1 (by decide)).trans ?_,
    (grid 18 (by decide) 6 1 (by decide)).trans ?_,
    (grid 18 (by decide) 3 2 (by decide)).trans ?_,
    (grid 18 (by decide) 4 2 (by decide)).trans ?_,
    (grid 18 (by decide) 5 2 (by decide)).trans ?_,
    (grid 18 (by decide) 6 2 (by decide)).trans ?_,
    (grid 18 (by decide) 7 2 (by decide)).trans ?_,
    (grid 18 (by decide) 3 3 (by decide)).trans ?_,
    (grid 18 (by decide) 4 3 (by decide)).trans ?_,
    (grid 18 (by decide) 6 3 (by decide)).trans ?_,
    (grid 18 (by decide) 7 3 (by decide)).trans ?_,
    (grid 18 (by decide) 8 3 (by decide)).trans ?_,
    (grid 18 (by decide) 7 4 (by decide)).trans ?_,
    (grid 18 (by decide) 8 4 (by decide)).trans ?_,
    (grid 18 (by decide) 9 4 (by decide)).trans ?_,
    (grid 18 (by decide) 8 5 (by decide)).trans ?_⟩
  all_goals unfold b slices
  all_goals decide +kernel

set_option maxHeartbeats 3200000 in
lemma patch (north : H1) (east : H2) (t : ℕ) (ht : 18 ≤ t) :
    cell 137 t 1 0 = false ∧
    cell 137 t 2 0 = decide (t % 2 = 0) ∧
    cell 137 t 3 0 = false ∧
    cell 137 t 4 0 = decide (t % 2 = 0) ∧
    cell 137 t 5 0 = false ∧
    cell 137 t 1 1 = decide (t % 2 = 1) ∧
    cell 137 t 2 1 = false ∧
    cell 137 t 3 1 = decide (t % 2 = 1) ∧
    cell 137 t 4 1 = false ∧
    cell 137 t 5 1 = decide (t % 2 = 1) ∧
    cell 137 t 6 1 = false ∧
    cell 137 t 3 2 = false ∧
    cell 137 t 4 2 = decide (t % 2 = 0) ∧
    cell 137 t 5 2 = false ∧
    cell 137 t 6 2 = decide (t % 2 = 0) ∧
    cell 137 t 7 2 = false ∧
    cell 137 t 3 3 = decide (t % 2 = 1) ∧
    cell 137 t 4 3 = false ∧
    cell 137 t 6 3 = false ∧
    cell 137 t 7 3 = decide (t % 2 = 1) ∧
    cell 137 t 8 3 = false ∧
    cell 137 t 7 4 = false ∧
    cell 137 t 8 4 = decide (t % 2 = 0) ∧
    cell 137 t 9 4 = false ∧
    cell 137 t 8 5 = false := by
  induction t, ht using Nat.le_induction with
  | base => exact initial
  | succ t ht ih =>
    obtain ⟨h10, h20, h30, h40, h50, h11, h21, h31, h41, h51, h61, h32, h42, h52, h62, h72, h33, h43, h63, h73, h83, h74, h84, h94, h85⟩ := ih
    have parity : (t % 2 = 0 ∧ (t+1) % 2 = 1) ∨ (t % 2 = 1 ∧ (t+1) % 2 = 0) := by omega
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · refine staysDark t 1 0 h10 ?_
      rcases parity with ⟨p,_⟩ | ⟨p,_⟩
      · exact (Or.inl (h20.trans (decide_eq_true p)))
      · exact (Or.inr (Or.inr (Or.inl (h11.trans (decide_eq_true p)))))
    · refine update t 2 0 h20 h30 h10 h21 ((reflect t 2).trans h21) ?_
      rcases parity with ⟨p,q⟩ | ⟨p,q⟩ <;> rw [p,q] <;> decide
    · refine staysDark t 3 0 h30 ?_
      rcases parity with ⟨p,_⟩ | ⟨p,_⟩
      · exact (Or.inl (h40.trans (decide_eq_true p)))
      · exact (Or.inr (Or.inr (Or.inl (h31.trans (decide_eq_true p)))))
    · refine update t 4 0 h40 h50 h30 h41 ((reflect t 4).trans h41) ?_
      rcases parity with ⟨p,q⟩ | ⟨p,q⟩ <;> rw [p,q] <;> decide
    · refine staysDark t 5 0 h50 ?_
      rcases parity with ⟨p,_⟩ | ⟨p,_⟩
      · exact (Or.inr (Or.inl (h40.trans (decide_eq_true p))))
      · exact (Or.inr (Or.inr (Or.inl (h51.trans (decide_eq_true p)))))
    · refine update t 1 1 h11 h21 ((swap t 0 1).trans h10) ((swap t 1 2).trans h21) h10 ?_
      rcases parity with ⟨p,q⟩ | ⟨p,q⟩ <;> rw [p,q] <;> decide
    · refine staysDark t 2 1 h21 ?_
      rcases parity with ⟨p,_⟩ | ⟨p,_⟩
      · exact (Or.inr (Or.inr (Or.inr (h20.trans (decide_eq_true p)))))
      · exact (Or.inl (h31.trans (decide_eq_true p)))
    · refine update t 3 1 h31 h41 h21 h32 h30 ?_
      rcases parity with ⟨p,q⟩ | ⟨p,q⟩ <;> rw [p,q] <;> decide
    · refine staysDark t 4 1 h41 ?_
      rcases parity with ⟨p,_⟩ | ⟨p,_⟩
      · exact (Or.inr (Or.inr (Or.inr (h40.trans (decide_eq_true p)))))
      · exact (Or.inl (h51.trans (decide_eq_true p)))
    · refine update t 5 1 h51 h61 h41 h52 h50 ?_
      rcases parity with ⟨p,q⟩ | ⟨p,q⟩ <;> rw [p,q] <;> decide
    · refine staysDark t 6 1 h61 ?_
      rcases parity with ⟨p,_⟩ | ⟨p,_⟩
      · exact (Or.inr (Or.inr (Or.inl (h62.trans (decide_eq_true p)))))
      · exact (Or.inr (Or.inl (h51.trans (decide_eq_true p))))
    · refine staysDark t 3 2 h32 ?_
      rcases parity with ⟨p,_⟩ | ⟨p,_⟩
      · exact (Or.inl (h42.trans (decide_eq_true p)))
      · exact (Or.inr (Or.inr (Or.inr (h31.trans (decide_eq_true p)))))
    · refine update t 4 2 h42 h52 h32 h43 h41 ?_
      rcases parity with ⟨p,q⟩ | ⟨p,q⟩ <;> rw [p,q] <;> decide
    · refine staysDark t 5 2 h52 ?_
      rcases parity with ⟨p,_⟩ | ⟨p,_⟩
      · exact (Or.inl (h62.trans (decide_eq_true p)))
      · exact (Or.inr (Or.inr (Or.inr (h51.trans (decide_eq_true p)))))
    · refine update t 6 2 h62 h72 h52 h63 h61 ?_
      rcases parity with ⟨p,q⟩ | ⟨p,q⟩ <;> rw [p,q] <;> decide
    · refine staysDark t 7 2 h72 ?_
      rcases parity with ⟨p,_⟩ | ⟨p,_⟩
      · exact (Or.inr (Or.inl (h62.trans (decide_eq_true p))))
      · exact (Or.inr (Or.inr (Or.inl (h73.trans (decide_eq_true p)))))
    · refine update t 3 3 h33 h43 ((swap t 2 3).trans h32) ((swap t 3 4).trans h43) h32 ?_
      rcases parity with ⟨p,q⟩ | ⟨p,q⟩ <;> rw [p,q] <;> decide
    · refine staysDark t 4 3 h43 ?_
      rcases parity with ⟨p,_⟩ | ⟨p,_⟩
      · exact (Or.inr (Or.inr (Or.inr (h42.trans (decide_eq_true p)))))
      · exact (Or.inr (Or.inl (h33.trans (decide_eq_true p))))
    · refine staysDark t 6 3 h63 ?_
      rcases parity with ⟨p,_⟩ | ⟨p,_⟩
      · exact (Or.inr (Or.inr (Or.inr (h62.trans (decide_eq_true p)))))
      · exact (Or.inl (h73.trans (decide_eq_true p)))
    · refine update t 7 3 h73 h83 h63 h74 h72 ?_
      rcases parity with ⟨p,q⟩ | ⟨p,q⟩ <;> rw [p,q] <;> decide
    · refine staysDark t 8 3 h83 ?_
      rcases parity with ⟨p,_⟩ | ⟨p,_⟩
      · exact (Or.inr (Or.inr (Or.inl (h84.trans (decide_eq_true p)))))
      · exact (Or.inr (Or.inl (h73.trans (decide_eq_true p))))
    · refine staysDark t 7 4 h74 ?_
      rcases parity with ⟨p,_⟩ | ⟨p,_⟩
      · exact (Or.inl (h84.trans (decide_eq_true p)))
      · exact (Or.inr (Or.inr (Or.inr (h73.trans (decide_eq_true p)))))
    · refine update t 8 4 h84 h94 h74 h85 h83 ?_
      rcases parity with ⟨p,q⟩ | ⟨p,q⟩ <;> rw [p,q] <;> decide
    · refine staysDark t 9 4 h94 ?_
      rcases parity with ⟨p,_⟩ | ⟨p,_⟩
      · exact (Or.inr (Or.inl (h84.trans (decide_eq_true p))))
      · rcases east t ht p with a | b | c
        · exact Or.inl a
        · exact Or.inr (Or.inr (Or.inl b))
        · exact Or.inr (Or.inr (Or.inr c))
    · refine staysDark t 8 5 h85 ?_
      rcases parity with ⟨p,_⟩ | ⟨p,_⟩
      · exact (Or.inr (Or.inr (Or.inr (h84.trans (decide_eq_true p)))))
      · rcases north t ht p with a | b | c
        · exact Or.inl a
        · exact Or.inr (Or.inl b)
        · exact Or.inr (Or.inr (Or.inl c))

lemma lights (north : H1) (east : H2) (t : ℕ) (ht : 18 ≤ t) :
    cell 137 t 6 2 = decide (t % 2 = 0) ∧ cell 137 t 7 3 = decide (t % 2 = 1) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h62, _, _, _, _, h73, _, _, _, _, _⟩ := patch north east t ht
  exact ⟨h62, h73⟩

lemma sibling : H1 → H2 → OMA.R_oeis_a279143_R2_H2_R1.H2 := by
  intro north east t ht hr
  exact (lights north east t ht).2.trans (decide_eq_true (by omega))

theorem main : H1 → H2 → OMA.R_oeis_a279143_R2_H2_R1.H1 := by
  intro north east t ht hr
  exact (lights north east t ht).1.trans (decide_eq_true (by omega))

/-- The two off-axis tests and the remaining cross input suffice for the
entire low-bit recurrence. -/
lemma low_recurrence (north : H1) (east : H2) (cross : OMA.R_oeis_a279143_R2_H2_R1.H3) :
    OMA.R_oeis_a279143_R2.H2 :=
  OMA.R_oeis_a279143_R2_H2_R1.main (main north east) (sibling north east) cross

end OMA.R_oeis_a279143_R2_H2_R1_H1_R1
