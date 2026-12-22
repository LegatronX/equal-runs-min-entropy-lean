module
public import EqualRuns.Finite
@[expose] public section
namespace C22

/-- Certificate for the order 4: 1 inequality. -/
def cert4 : List Step := [
  { row := [-4, 3]
    rays := [[0, 1], [3, 4]]
    certs := [(1, [0, 1])]
    A := 4, G := 0x300060009000c, w := 3
    W := 0x21a565 }]

theorem check4 : allOK 4 3 cert4 = true := by decide +kernel
end C22
