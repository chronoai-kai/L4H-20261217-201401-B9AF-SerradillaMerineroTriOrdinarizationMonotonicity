import TailGenerator

namespace TailGenerator

private def gaps : Finset ℕ := {1, 2, 3, 4, 7, 8, 9, 13, 14}

private def S : AddSubmonoid ℕ where
  carrier := {n | n ∉ gaps}
  zero_mem' := by decide
  add_mem' := by
    intro a b ha hb
    change a ∉ gaps at ha
    change b ∉ gaps at hb
    change a+b ∉ gaps
    simp [gaps] at *
    omega

private theorem eligible : serradillaEligible 9 2 S := by
  refine ⟨?_, ?_, 5, 14, 13, 9, ?_, by decide, ?_, ?_⟩
  · have eq : serradillaGaps S = (gaps : Set ℕ) := by
      ext n
      change ¬(n ∉ gaps) ↔ n ∈ gaps
      simp
    rw [eq]
    exact ⟨gaps.finite_toSet, by rw [Set.ncard_coe_finset]; decide⟩
  · have eq : serradillaDepthSet S 9 = ({5, 6} : Set ℕ) := by
      ext n
      change (0 < n ∧ n ≤ 9-2 ∧ n ∉ gaps) ↔ n = 5 ∨ n = 6
      simp [gaps]
      omega
    simp [eq]
  · refine ⟨by change 0 < 5 ∧ 5 ∉ gaps; decide, ?_⟩
    intro n h
    change 0 < n ∧ n ∉ gaps at h
    simp [gaps] at h
    omega
  · refine ⟨by decide, by decide, ?_, ?_, ?_, ?_⟩
    · change ¬(14 ∉ gaps); decide
    · change ¬(13 ∉ gaps); decide
    · change ¬(9 ∉ gaps); decide
    · intro n hn hg
      change ¬(n ∉ gaps) at hg
      simp [gaps] at hg
      omega
  · change ∀ a b : ℕ, (a = 9 ∨ (a ∉ gaps ∧ a ≠ 5)) →
      (b = 9 ∨ (b ∉ gaps ∧ b ≠ 5)) →
      (a+b = 9 ∨ (a+b ∉ gaps ∧ a+b ≠ 5))
    intro a b
    simp [gaps]
    omega

private theorem deletablePositions {k : ℕ} (h : Deletable S k) :
    k = 5 ∨ k = 6 ∨ k = 19 := by
  obtain ⟨pos, mem, primitive⟩ := h
  have blocked (a b : ℕ) (ha : a ∉ gaps) (hb : b ∉ gaps) (ha' : a ≠ k) (hb' : b ≠ k) :
      a+b ≠ k := primitive a b ha hb ha' hb'
  have limit : k < 20 := by
    by_contra! large
    apply blocked 5 (k-5) (by decide) (by simp [gaps]; omega) (by omega) (by omega)
    omega
  change k ∉ gaps at mem
  interval_cases k <;> first
    | decide
    | exact False.elim (mem (by decide))
    | exact False.elim (blocked 5 5 (by decide) (by decide) (by decide) (by decide) rfl)
    | exact False.elim (blocked 5 6 (by decide) (by decide) (by decide) (by decide) rfl)
    | exact False.elim (blocked 6 6 (by decide) (by decide) (by decide) (by decide) rfl)
    | exact False.elim (blocked 5 10 (by decide) (by decide) (by decide) (by decide) rfl)
    | exact False.elim (blocked 5 11 (by decide) (by decide) (by decide) (by decide) rfl)
    | exact False.elim (blocked 5 12 (by decide) (by decide) (by decide) (by decide) rfl)
    | exact False.elim (blocked 6 12 (by decide) (by decide) (by decide) (by decide) rfl)

/-- At genus nine and depth two, deleting any single generator from this
    semigroup fails to produce an eligible genus-ten semigroup of depth two. -/
theorem genus_nine_single_deletion_obstruction :
    ∃ U : AddSubmonoid ℕ, serradillaEligible 9 2 U ∧
      ∀ k (hk : Deletable U k), ¬serradillaEligible 10 2 (remove U k hk) := by
  refine ⟨S, eligible, ?_⟩
  intro k hk next
  rcases deletablePositions hk with rfl | rfl | rfl
  · have eq : serradillaDepthSet (remove S 5 hk) 10 = {6} := by
      ext n
      change (0 < n ∧ n ≤ 10-2 ∧ (n ∉ gaps ∧ n ≠ 5)) ↔ n = 6
      simp [gaps]
      omega
    simpa [eq] using next.2.1
  · have eq : serradillaDepthSet (remove S 6 hk) 10 = {5} := by
      ext n
      change (0 < n ∧ n ≤ 10-2 ∧ (n ∉ gaps ∧ n ≠ 6)) ↔ n = 5
      simp [gaps]
      omega
    simpa [eq] using next.2.1
  · obtain ⟨_, _, m, f₁, f₂, f₃, minm, _, ⟨h₃₂, h₂₁, gap₁, gap₂, gap₃, top⟩, swap⟩ := next
    have min5 : 0 < (5 : ℕ) ∧ 5 ∈ remove S 19 hk := by
      change 0 < (5 : ℕ) ∧ (5 ∉ gaps ∧ 5 ≠ 19)
      decide
    have upper : m ≤ 5 := minm.2 min5
    have member := minm.1
    change 0 < m ∧ (m ∉ gaps ∧ m ≠ 19) at member
    have m5 : m = 5 := by simp [gaps] at member; omega
    have h19 := top 19
    have h14 := top 14
    have h13 := top 13
    have at19 : (19 : ℕ) ∉ remove S 19 hk := by
      change ¬(19 ∉ gaps ∧ (19 : ℕ) ≠ 19); decide
    have at14 : (14 : ℕ) ∉ remove S 19 hk := by
      change ¬(14 ∉ gaps ∧ (14 : ℕ) ≠ 19); decide
    have at13 : (13 : ℕ) ∉ remove S 19 hk := by
      change ¬(13 ∉ gaps ∧ (13 : ℕ) ≠ 19); decide
    have cap19 := fun h => h19 h at19
    have cap14 := fun h => h14 h at14
    have cap13 := fun h => h13 h at13
    change ¬(f₁ ∉ gaps ∧ f₁ ≠ 19) at gap₁
    change ¬(f₂ ∉ gaps ∧ f₂ ≠ 19) at gap₂
    change ¬(f₃ ∉ gaps ∧ f₃ ≠ 19) at gap₃
    have f3 : f₃ = 13 := by
      simp [gaps] at gap₁ gap₂ gap₃
      omega
    subst f₃
    subst m
    have bad := swap 6 13
    change (6 = 13 ∨ ((6 ∉ gaps ∧ (6 : ℕ) ≠ 19) ∧ (6 : ℕ) ≠ 5)) →
      (13 = 13 ∨ ((13 ∉ gaps ∧ (13 : ℕ) ≠ 19) ∧ (13 : ℕ) ≠ 5)) →
      (6 + 13 = 13 ∨ ((6+13 ∉ gaps ∧ (6+13 : ℕ) ≠ 19) ∧ (6+13 : ℕ) ≠ 5)) at bad
    exact (by decide : ¬(6 + 13 = 13 ∨ ((6+13 ∉ gaps ∧ (6+13 : ℕ) ≠ 19) ∧ (6+13 : ℕ) ≠ 5)))
      (bad (by decide) (by decide))

end TailGenerator

#print axioms TailGenerator.genus_nine_single_deletion_obstruction
