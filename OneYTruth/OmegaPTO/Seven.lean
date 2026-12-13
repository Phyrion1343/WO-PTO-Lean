import OneYTruth.OmegaPTO.HelperTravel
import OneYTruth.OmegaPTO.TableRounds

/-! Each payment needs at most three preliminary cuts and one final cut.
Unneeded helpers may simply be dropped from the reservation. -/
namespace OmegaY.PTO
open Canonical Table Table.Ledger

theorem canPay (K r : Nat) : CanPay K r := by
  intro n M c a k x N H v pay s
  rcases s.tracks.disc.split (build_normal_of_success s.run) pay with
    ⟨E,g,refresh,ready⟩ | ⟨j,q⟩
  · let p := s.limit (N:=N+1) E (s.tracks.refresh g refresh)
    exact p.execute pay ready
  · obtain ⟨w,z,d,ready⟩ := s.issue (N:=N+1) pay q
    obtain ⟨t,h,l⟩ := z.execute pay ready
    exact ⟨t,h,l.trans d⟩

theorem seven (K r : Nat) (pos : 0 < K) : Seven K r :=
  simulate (canPay K r) pos

end OmegaY.PTO
#print axioms OmegaY.PTO.seven

