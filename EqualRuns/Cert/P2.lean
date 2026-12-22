module
public import EqualRuns.Finite
@[expose] public section
namespace C22

/-- Certificate for the order 2: 1 inequality. -/
def cert2 : List Step := [
  { row := [-1, 2]
    rays := [[0, 1], [2, 1]]
    certs := [(1, [0, 1])]
    A := 1, G := 0x20004, w := 1
    W := 0x1 }]

theorem check2 : allOK 2 2 cert2 = true := by decide +kernel
end C22
