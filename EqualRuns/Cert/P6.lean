module
public import EqualRuns.Finite
@[expose] public section
namespace C22

/-- Certificate for the order 6: 5 inequalities. -/
def cert6 : List Step := [
  { row := [-11, 0, 0, 5]
    rays := [[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [5, 0, 0, 11]]
    certs := [(1, [0, 0, 0, 1])]
    A := 11, G := 0x5000a000f00140019001e, w := 5
    W := 0x384c059524429c97350d19d8e4c9b2249f254592 },
  { row := [-1, 0, 4, 0]
    rays := [[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [20, 0, 5, 44]]
    certs := [(1, [0, 0, 0, 1])]
    A := 1, G := 0x40008000c0010, w := 2
    W := 0x989b9bbf9bbfbfff },
  { row := [-16, 0, 1, 7]
    rays := [[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [5, 0, 3, 11], [4, 0, 1, 9]]
    certs := [(1, [0, 0, 0, 4, 0]), (1, [0, 0, 0, 0, 35])]
    A := 16, G := 0x7000e0016001e0026002e, w := 5
    W := 0x5892089da65beadacd94226356ee7b36efb7ea5b },
  { row := [0, 1, 0, 0]
    rays := [[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [5, 0, 3, 11], [4, 0, 1, 9]]
    certs := []
    A := 0, G := 0x100020003, w := 0
    W := 0x0 },
  { row := [-9, 1, 0, 4]
    rays := [[0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1], [4, 0, 1, 9], [5, 1, 3, 11]]
    certs := [(1, [0, 0, 0, 0, 1]), (1, [0, 7, 0, 5, 0])]
    A := 9, G := 0x40008000c00110016001b, w := 4
    W := 0x6150947368b7ba6b259b7eaf3ecf8eaf }]

theorem check6 : allOK 6 5 cert6 = true := by decide +kernel
end C22
