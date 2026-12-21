import CanonicalDeletion

namespace TailGenerator

private def tailGaps : Finset ℕ := {1,2,3,4,7,8,9}
private def betweenGaps : Finset ℕ := {1,2,3,4,6,8,9}
private def commonGaps : Finset ℕ := {1,2,3,4,6,7,8,9}

private def ofGaps (G : Finset ℕ) (zero : 0 ∉ G)
    (closed : ∀ a b, a ∉ G → b ∉ G → a + b ∉ G) : AddSubmonoid ℕ where
  carrier := {x | x ∉ G}
  zero_mem' := zero
  add_mem' := fun hx hy => closed _ _ hx hy

private def tailSource : AddSubmonoid ℕ :=
  ofGaps tailGaps (by decide) (by
    intro a b ha hb
    simp [tailGaps, Finset.mem_insert, Finset.mem_singleton] at *
    omega)

private def betweenSource : AddSubmonoid ℕ :=
  ofGaps betweenGaps (by decide) (by
    intro a b ha hb
    simp [betweenGaps, Finset.mem_insert, Finset.mem_singleton] at *
    omega)

private def commonImage : AddSubmonoid ℕ :=
  ofGaps commonGaps (by decide) (by
    intro a b ha hb
    simp [commonGaps, Finset.mem_insert, Finset.mem_singleton] at *
    omega)

private theorem gapEq (G : Finset ℕ) (zero : 0 ∉ G)
    (closed : ∀ a b, a ∉ G → b ∉ G → a + b ∉ G) :
    serradillaGaps (ofGaps G zero closed) = (G : Set ℕ) := by
  classical
  ext a
  change ¬(a ∉ G) ↔ a ∈ G
  simp

private theorem tailEligible : serradillaEligible 7 1 tailSource := by
  refine ⟨?_, ?_, 5, 9, 8, 7, ?_, by decide, ?_, ?_⟩
  · rw [show serradillaGaps tailSource = (tailGaps : Set ℕ) from gapEq _ _ _]
    exact ⟨tailGaps.finite_toSet, by rw [Set.ncard_coe_finset]; decide⟩
  · have eq : serradillaDepthSet tailSource 7 = {5} := by
      ext a
      change (0 < a ∧ a ≤ 7-2 ∧ a ∉ tailGaps) ↔ a = 5
      simp [tailGaps, Finset.mem_insert, Finset.mem_singleton]
      omega
    simp [eq]
  · refine ⟨?_, ?_⟩
    · change 0 < 5 ∧ 5 ∉ tailGaps
      decide
    · intro a h
      change 0 < a ∧ a ∉ tailGaps at h
      simp [tailGaps, Finset.mem_insert, Finset.mem_singleton] at h
      omega
  · refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
    · change ¬(9 ∉ tailGaps)
      decide
    · change ¬(8 ∉ tailGaps)
      decide
    · change ¬(7 ∉ tailGaps)
      decide
    · intro a ha gap
      change ¬(a ∉ tailGaps) at gap
      simp [tailGaps, Finset.mem_insert, Finset.mem_singleton] at gap
      omega
  · change ∀ a b : ℕ, (a = 7 ∨ (a ∉ tailGaps ∧ a ≠ 5)) →
      (b = 7 ∨ (b ∉ tailGaps ∧ b ≠ 5)) →
      (a + b = 7 ∨ (a + b ∉ tailGaps ∧ a + b ≠ 5))
    intro a b
    simp [tailGaps, Finset.mem_insert, Finset.mem_singleton]
    omega

private theorem commonEligible : serradillaEligible 8 1 commonImage := by
  refine ⟨?_, ?_, 5, 9, 8, 7, ?_, by decide, ?_, ?_⟩
  · rw [show serradillaGaps commonImage = (commonGaps : Set ℕ) from gapEq _ _ _]
    exact ⟨commonGaps.finite_toSet, by rw [Set.ncard_coe_finset]; decide⟩
  · have eq : serradillaDepthSet commonImage 8 = {5} := by
      ext a
      change (0 < a ∧ a ≤ 8-2 ∧ a ∉ commonGaps) ↔ a = 5
      simp [commonGaps, Finset.mem_insert, Finset.mem_singleton]
      omega
    simp [eq]
  · refine ⟨?_, ?_⟩
    · change 0 < 5 ∧ 5 ∉ commonGaps
      decide
    · intro a h
      change 0 < a ∧ a ∉ commonGaps at h
      simp [commonGaps, Finset.mem_insert, Finset.mem_singleton] at h
      omega
  · refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
    · change ¬(9 ∉ commonGaps)
      decide
    · change ¬(8 ∉ commonGaps)
      decide
    · change ¬(7 ∉ commonGaps)
      decide
    · intro a ha gap
      change ¬(a ∉ commonGaps) at gap
      simp [commonGaps, Finset.mem_insert, Finset.mem_singleton] at gap
      omega
  · change ∀ a b : ℕ, (a = 7 ∨ (a ∉ commonGaps ∧ a ≠ 5)) →
      (b = 7 ∨ (b ∉ commonGaps ∧ b ≠ 5)) →
      (a + b = 7 ∨ (a + b ∉ commonGaps ∧ a + b ≠ 5))
    intro a b
    simp [commonGaps, Finset.mem_insert, Finset.mem_singleton]
    omega

private theorem betweenEligible : serradillaEligible 7 1 betweenSource := by
  refine ⟨?_, ?_, 5, 9, 8, 6, ?_, by decide, ?_, ?_⟩
  · rw [show serradillaGaps betweenSource = (betweenGaps : Set ℕ) from gapEq _ _ _]
    exact ⟨betweenGaps.finite_toSet, by rw [Set.ncard_coe_finset]; decide⟩
  · have eq : serradillaDepthSet betweenSource 7 = {5} := by
      ext a
      change (0 < a ∧ a ≤ 7-2 ∧ a ∉ betweenGaps) ↔ a = 5
      simp [betweenGaps, Finset.mem_insert, Finset.mem_singleton]
      omega
    simp [eq]
  · refine ⟨?_, ?_⟩
    · change 0 < 5 ∧ 5 ∉ betweenGaps
      decide
    · intro a h
      change 0 < a ∧ a ∉ betweenGaps at h
      simp [betweenGaps, Finset.mem_insert, Finset.mem_singleton] at h
      omega
  · refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
    · change ¬(9 ∉ betweenGaps)
      decide
    · change ¬(8 ∉ betweenGaps)
      decide
    · change ¬(6 ∉ betweenGaps)
      decide
    · intro a ha gap
      change ¬(a ∉ betweenGaps) at gap
      simp [betweenGaps, Finset.mem_insert, Finset.mem_singleton] at gap
      omega
  · change ∀ a b : ℕ, (a = 6 ∨ (a ∉ betweenGaps ∧ a ≠ 5)) →
      (b = 6 ∨ (b ∉ betweenGaps ∧ b ≠ 5)) →
      (a + b = 6 ∨ (a + b ∉ betweenGaps ∧ a + b ≠ 5))
    intro a b
    simp [betweenGaps, Finset.mem_insert, Finset.mem_singleton]
    omega

private theorem tailDeletion : Deletable tailSource 6 := by
  refine ⟨by decide, by change 6 ∉ tailGaps; decide, ?_⟩
  intro a b
  change a ∉ tailGaps → b ∉ tailGaps → a ≠ 6 → b ≠ 6 → a + b ≠ 6
  simp [tailGaps, Finset.mem_insert, Finset.mem_singleton]
  omega

private theorem betweenDeletion : Deletable betweenSource 7 := by
  refine ⟨by decide, by change 7 ∉ betweenGaps; decide, ?_⟩
  intro a b
  change a ∉ betweenGaps → b ∉ betweenGaps → a ≠ 7 → b ≠ 7 → a + b ≠ 7
  simp [betweenGaps, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- A canonical deletion below the third-largest gap and a deletion between the
    second- and third-largest gaps can give the same eligible image. -/
theorem genus_seven_deletion_collision :
    ∃ S T U : AddSubmonoid ℕ,
      S ≠ T ∧ serradillaEligible 7 1 S ∧ serradillaEligible 7 1 T ∧ serradillaEligible 8 1 U ∧
      ∃ hs : Deletable S 6, ∃ ht : Deletable T 7,
        EarlierGapsBlocked S 6 6 ∧ remove S 6 hs = U ∧ remove T 7 ht = U := by
  refine ⟨tailSource, betweenSource, commonImage, ?_, tailEligible, betweenEligible, commonEligible,
    tailDeletion, betweenDeletion, ?_, ?_, ?_⟩
  · intro same
    have six : 6 ∈ tailSource := by change 6 ∉ tailGaps; decide
    exact (show 6 ∉ betweenSource by change ¬(6 ∉ betweenGaps); decide) (same ▸ six)
  · intro k hlo hhi _
    omega
  · ext x
    change (x ∉ tailGaps ∧ x ≠ 6) ↔ x ∉ commonGaps
    simp [tailGaps, commonGaps, Finset.mem_insert, Finset.mem_singleton]
    omega
  · ext x
    change (x ∉ betweenGaps ∧ x ≠ 7) ↔ x ∉ commonGaps
    simp [betweenGaps, commonGaps, Finset.mem_insert, Finset.mem_singleton]
    omega

end TailGenerator

#print axioms TailGenerator.genus_seven_deletion_collision
