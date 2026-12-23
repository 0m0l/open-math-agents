import OMAStatements.S_mo_161032

open OMA.S_mo_161032

theorem OMA.solution : type_of% @OMA.S_mo_161032.main := by
  intro T D R
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Barcan and Converse-Barcan for G and H
    intro α t
    exact ⟨⟨fun h s hrs x => h x s hrs, fun h x s hrs => h s hrs x⟩,
           ⟨fun h s hsr x => h x s hsr, fun h x s hsr => h s hsr x⟩⟩
  · -- G α → F α ↔ right-serial
    constructor
    · intro h t
      rcases h (fun _ => True) t (fun _ _ => trivial) with ⟨s, hts, _⟩
      exact ⟨s, hts⟩
    · intro hser φ t hG
      rcases hser t with ⟨s, hts⟩
      exact ⟨s, hts, hG s hts⟩
  · -- H α → P α ↔ left-serial
    constructor
    · intro h t
      rcases h (fun _ => True) t (fun _ _ => trivial) with ⟨s, hst, _⟩
      exact ⟨s, hst⟩
    · intro hser φ t hH
      rcases hser t with ⟨s, hst⟩
      exact ⟨s, hst, hH s hst⟩
  · -- G α → GG α ↔ transitive
    constructor
    · intro h t₁ t₂ t₃ h12 h23
      exact h (fun s => R t₁ s) t₁ (fun _ hs => hs) t₂ h12 t₃ h23
    · intro htrans φ t hG t₂ h12 t₃ h23
      exact hG t₃ (htrans t t₂ t₃ h12 h23)
  · -- H α → HH α ↔ transitive
    constructor
    · intro h t₁ t₂ t₃ h12 h23
      exact h (fun s => R s t₃) t₃ (fun _ hs => hs) t₂ h23 t₁ h12
    · intro htrans φ t hH t₂ h2t t₁ h12
      exact hH t₁ (htrans t₁ t₂ t h12 h2t)
  · -- FG α → GF α ↔ forward-confluent
    constructor
    · intro h t t₁ t₂ ht1 ht2
      have hFG : F R (G R (fun s => R t₁ s)) t := ⟨t₁, ht1, fun _ hs => hs⟩
      rcases h (fun s => R t₁ s) t hFG t₂ ht2 with ⟨t₃, h23, h13⟩
      exact ⟨t₃, h13, h23⟩
    · intro hconf φ t ⟨t₁, ht1, hG1⟩ t₂ ht2
      rcases hconf t t₁ t₂ ht1 ht2 with ⟨t₃, h13, h23⟩
      exact ⟨t₃, h23, hG1 t₃ h13⟩
  · -- PH α → HP α ↔ backward-confluent
    constructor
    · intro h t t₁ t₂ h1t h2t
      have hPH : P R (H R (fun s => R s t₁)) t := ⟨t₁, h1t, fun _ hs => hs⟩
      rcases h (fun s => R s t₁) t hPH t₂ h2t with ⟨t₃, h32, h31⟩
      exact ⟨t₃, h31, h32⟩
    · intro hconf φ t ⟨t₁, h1t, hH1⟩ t₂ h2t
      rcases hconf t t₁ t₂ h1t h2t with ⟨t₃, h31, h32⟩
      exact ⟨t₃, h32, hH1 t₃ h31⟩
